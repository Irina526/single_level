# usage: nice -n 19 python lro_inventory.py [contexts] [contexts for the ideal rules] [parts, e.g. AB or C] ; the inventory example of the LRO paper (10 shops, linear sales rules, 21 uncertain rows). How much can ANY rule gain over the one-size ellipsoid if both know the true distribution? No training.
# data_factor_copy.py is an unchanged copy of the paper's data module; settings from configs/_base.yaml. Demand u = mu + e + ell f, e normal, f Student-t with 5 degrees of freedom, then clipped to [0, 120].
# Sales rule of shop i: w_i(u) = a_i + Y_i (u - mu). Rows: cost <= t ; w_i <= s_i ; w_i <= u_i. One size: ellipsoid with the true mean and covariance as in the paper. Solved with ECOS.
# Sizes by context: the same ellipsoid, size chosen in every context with ONE common price of risk kappa (Theorem 11 in theory_general.md), counted violations, at most 30% per context.
# Ideal rules, one common price kappa: minimize t + gam E cost + kappa E[(worst row)^+] over stock, linear sales rule and promise. Convex, Newton with a decreasing smoothing width. kappa must exceed (1 + gam) sum r, because breaking all rows by the same amount counts once.
# Part D, the formula W KL(price share || risk share) of theory_when.md, Theorems 3 and 4, from the one-size solution alone: dual prices, true risk and hazard of every single row. No search for a better rule.
# Part E, the ideal rules of B and C for promise + average at the prices found there, on 100 contexts (tails of B and C rest on two contexts).
# Part C, ideal rules with COUNTED violations: the same with kappa P(some row fails), logistic smoothing with decreasing width, damped Newton from the one-size decision. Local optimum; starting from the ideal rule of part B gave the same values in three contexts.
# Size and kappa give a 10% JOINT violation on average over contexts, on fresh draws. "feasible draws": scores as in the paper. "all draws": impossible sales are cut to what can be sold, min(w, s, u). Rows may be exceeded by .02 units (stock per shop is about 20).
import os,sys,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'; os.environ['VECLIB_MAXIMUM_THREADS']='1'; sys.dont_write_bytecode=True
import numpy as np, ecos; from scipy import sparse as sp; from scipy.special import log_ndtr; from scipy.optimize import minimize; import data_factor_copy as D; t0=time.process_time()
M=int(sys.argv[1]) if len(sys.argv)>1 else 200; M0=int(sys.argv[2]) if len(sys.argv)>2 else 20; TOL=.02; PARTS=sys.argv[3] if len(sys.argv)>3 else 'ABC'; n,k,NU=10,3,5.; S=2500; SI=1500; r_nom,cap,Cap,tc,hc,d=D.make_problem_data(n,k,2.,4.,30.,50.,.92,15.); th=tc+hc; I=np.eye(n)
R,ctx,MU,SIG,(DV,FV,EL)=D.gen_context_and_moments(n,M,4242,r_nom,d,k=k,base_var=.3,signal_scale=6.,return_scale=15.,factor_share=.75,season_amp=.8,promo_scale=1.3,comp_scale=.15,promo_curvature=-1.3,variance_power=2.,return_parts=True)
def draw(i,seed): rng=np.random.RandomState([seed,i]); return np.clip(MU[i]+rng.normal(size=(S,n))*np.sqrt(DV[i])+np.outer(rng.standard_t(NU,S)*np.sqrt(FV[i]*(NU-2)/NU),EL[i]),0,120)
U=np.array([draw(i,4) for i in range(M)]); SD=np.sqrt(np.einsum('ijj->ij',SIG))
def onesize(i,rho,supp,dual=False):                                                                               # v = (s, a, Y by rows, t [, nu by rows]); with support: worst case of G'u over the ellipsoid and u >= 0 is min over nu >= 0 of (G+nu)'mu + rho |Q(G+nu)|
    Q=np.linalg.cholesky(SIG[i]).T; N0=2*n+n*n+1; N=N0+(n*(2*n+1) if supp else 0); iY=lambda l:2*n+n*l+np.arange(n); L0=[np.c_[-I,np.zeros((n,N-n))],np.c_[I,np.zeros((n,N-n))]]; h0=[np.zeros(n),cap]; G=[];h=[]
    if supp: L0.append(-np.eye(N)[N0:]); h0.append(np.zeros(N-N0))
    def cone(m,m0,A,a0):
        if supp: j=N0+n*len(G)+np.arange(n); A=A.copy(); m=m.copy(); A[:,j]=I; m[j]+=MU[i]
        g=np.zeros((n+1,N)); g[0]=m; g[1:]=-rho*(Q@A); G.append(g); h.append(np.r_[m0,rho*(Q@a0)])
    m=np.zeros(N); m[:n]=th; m[n:2*n]=-R[i]; m[N0-1]=-1; A=np.zeros((n,N))
    for l in range(n): A[:,iY(l)]=-I*R[i][l]
    cone(m,0.,A,np.zeros(n))
    for l in range(n):
        for lo in (0,1): m=np.zeros(N); m[n+l]=1; A=np.zeros((n,N)); A[:,iY(l)]=I; m[l]=0 if lo else -1; cone(m,MU[i][l] if lo else 0.,A,-I[l] if lo else np.zeros(n))
    c=np.zeros(N); c[N0-1]=1; nl=sum(len(q) for q in h0); s=ecos.solve(c,sp.csc_matrix(np.vstack(L0+G)),np.concatenate(h0+h),dict(l=nl,q=[n+1]*(2*n+1)),sp.csc_matrix(np.r_[np.ones(n),np.zeros(N-n)][None]),np.array([Cap]),verbose=False); v=s['x']; out=(v[:n],v[n:2*n],v[2*n:N0-1].reshape(n,n),v[N0-1]); return out+(s['z'][nl::n+1],) if dual else out
def ideal(i,kap,gam,st=None,sms=(4,2,1,.5,.25,.12,.06,.03,.015),info=False):                                  # Newton with a decreasing smoothing width; v = (s, (a_i, Y_i scaled) by shop, t), Hessian from its structure
    S=SI; Ui=draw(i,3)[:S]; q=SD[i]; X1=np.c_[np.ones(S),(Ui-MU[i])/q]; m1=n+1; N=n+n*m1+1; r=R[i]; xm=X1.mean(0); c=np.zeros(N); c[:n]=gam*th; c[n:-1]=-gam*np.outer(r,xm).ravel(); c[-1]=1
    v=np.zeros(N); v[:n]=Cap/n; C=np.zeros((n,m1)); C[:,0]=np.minimum(Cap/n,MU[i]*.6); v[n:-1]=C.ravel(); v[-1]=th@v[:n]-r@C[:,0]+20; it=0
    def parts(v,sm,hess):
        s_=v[:n]; C=v[n:-1].reshape(n,m1); w=X1@C.T; G=np.c_[(th@s_-w@r-v[-1]),w-s_,w-Ui]; m=G.max(1); E=np.exp((G-m[:,None])/sm); se=E.sum(1); mx=m+sm*np.log(se); bl=np.r_[s_,cap-s_]
        if bl.min()<=0: return np.inf,None,None
        mu_=sm*.05; f=c@v+kap*(sm*np.logaddexp(0,mx/sm)).mean()-mu_*np.log(bl).sum()
        if not hess: return f,None,None
        P=1/(1+np.exp(-np.clip(mx/sm,-60,60))); W=E/se[:,None]; B=np.empty((S,N)); B[:,:n]=W[:,[0]]*th-W[:,1:n+1]; be=-W[:,[0]]*r+W[:,1:n+1]+W[:,n+1:]; B[:,n:-1]=(be[:,:,None]*X1[:,None,:]).reshape(S,-1); B[:,-1]=-W[:,0]; B*=P[:,None]
        g=c+kap*B.mean(0); g[:n]+=-mu_/s_+mu_/(cap-s_); H=-B.T@B; a0=np.empty((S,N)); a0[:,:n]=th; a0[:,n:-1]=(-r[None,:,None]*X1[:,None,:]).reshape(S,-1); a0[:,-1]=-1; a0*=np.sqrt(P*W[:,0])[:,None]; H+=a0.T@a0
        for l in range(n): j=n+l*m1+np.arange(m1); o=P*W[:,1+l]; x_=o@X1; H[l,l]+=o.sum(); H[l,j]-=x_; H[j,l]-=x_; H[np.ix_(j,j)]+=(X1*(o+P*W[:,n+1+l])[:,None]).T@X1
        H*=kap/S/sm; H[np.arange(n),np.arange(n)]+=mu_/s_**2+mu_/(cap-s_)**2; return f,g,H
    for sm in sms:
        for _ in range(25):
            f,g,H=parts(v,sm,True); KK=np.zeros((N+1,N+1)); KK[:N,:N]=H+1e-9*np.trace(H)/N*np.eye(N); KK[N,:n]=KK[:n,N]=1; d=np.linalg.solve(KK,np.r_[-g,0])[:N]; dec=-g@d; a=1.; it+=1
            while a>1e-8 and not parts(v+a*d,sm,False)[0]<=f-1e-4*a*dec: a/=2
            v=v+a*d
            if dec<1e-4 or a<=1e-8: break
    C=v[n:-1].reshape(n,m1); out=(v[:n],C[:,0],C[:,1:]/q,v[-1]); return out+((it,dec),) if info else out
def count(i,kap,gam,st,hs=(.8,.4,.2,.1,.05,.025),cap_=.4,maxit=40):                                     # local optimum of t + gam E cost + kap P(some row fails), logistic smoothing width h, start st
    S=SI; Ui=draw(i,3)[:S]; q=SD[i]; X1=np.c_[np.ones(S),(Ui-MU[i])/q]; m1=n+1; N=n+n*m1+1; r=R[i]; xm=X1.mean(0); c=np.zeros(N); c[:n]=gam*th; c[n:-1]=-gam*np.outer(r,xm).ravel(); c[-1]=1
    s0,a0,Y0,t0_=st; v=np.zeros(N); v[:n]=np.clip(s0,.05,cap-.05); v[:n]+=(Cap-v[:n].sum())/n; v[n:-1]=np.c_[a0,Y0*q].ravel(); v[-1]=t0_
    def parts(v,h,hess):
        sm=h/5; s_=v[:n]; C=v[n:-1].reshape(n,m1); w=X1@C.T; G=np.c_[(th@s_-w@r-v[-1]),w-s_,w-Ui]; m=G.max(1); E=np.exp((G-m[:,None])/sm); se=E.sum(1); mx=m+sm*np.log(se); bl=np.r_[s_,cap-s_]
        if bl.min()<=0: return np.inf,None,None
        z=np.clip(mx/h-2.2,-50,50); P=1/(1+np.exp(-z)); mu_=.02; f=c@v+kap*P.mean()-mu_*np.log(bl).sum()             # a row at its limit counts as .1 of a violation
        if P.mean()>cap_: f=np.inf
        if not hess: return f,None,None
        d1=P*(1-P)/h; d2=np.maximum(P*(1-P)*(1-2*P),0)/h**2; W=E/se[:,None]; B=np.empty((S,N)); B[:,:n]=W[:,[0]]*th-W[:,1:n+1]; be=-W[:,[0]]*r+W[:,1:n+1]+W[:,n+1:]; B[:,n:-1]=(be[:,:,None]*X1[:,None,:]).reshape(S,-1); B[:,-1]=-W[:,0]
        g=c+kap*(d1[:,None]*B).mean(0); g[:n]+=-mu_/s_+mu_/(cap-s_); H=(B*(d2-d1/sm)[:,None]).T@B; a0=np.empty((S,N)); a0[:,:n]=th; a0[:,n:-1]=(-r[None,:,None]*X1[:,None,:]).reshape(S,-1); a0[:,-1]=-1; a0*=np.sqrt(d1*W[:,0]/sm)[:,None]; H+=a0.T@a0
        for l in range(n): j=n+l*m1+np.arange(m1); o=d1*W[:,1+l]/sm; x_=o@X1; H[l,l]+=o.sum(); H[l,j]-=x_; H[j,l]-=x_; H[np.ix_(j,j)]+=(X1*(o+d1*W[:,n+1+l]/sm)[:,None]).T@X1
        H*=kap/S; H[np.arange(n),np.arange(n)]+=mu_/s_**2+mu_/(cap-s_)**2; return f,g,H
    lam=1e-3; it=0; h0=hs[0]
    for h in hs:
        dl=2.2*(h0-h); h0=h; v[n:-1]-=np.r_[dl,np.zeros(n)].repeat(1)[None].repeat(n,0).ravel(); v[-1]+=(r.sum()+1)*dl        # keep every row at the same place relative to the smoothed limit
        for _ in range(maxit):
            f,g,H=parts(v,h,True)
            if not np.isfinite(f): return None
            while True:
                KK=np.zeros((N+1,N+1)); KK[:N,:N]=H+lam*np.eye(N); KK[N,:n]=KK[:n,N]=1; d=np.linalg.solve(KK,np.r_[-g,0])[:N]; dec=-g@d; fn=parts(v+d,h,False)[0]; it+=1
                if fn<=f-1e-4*dec and dec>0: v=v+d; lam=max(lam/4,1e-7); break
                lam*=5
                if lam>1e7: break
            if lam>1e7 or abs(f-fn)<1e-3: lam=1e-3; break
    C=v[n:-1].reshape(n,m1); return v[:n],C[:,0],C[:,1:]/q,v[-1],it
def score(Z,J):                                                                                        # 0 violation, 1 infeasible, 2-4 average, VaR90, CVaR90 on feasible draws, 5-7 the same on all draws with possible sales, 8 promise ; by context: 9 violation, 10 promise
    v=[];inf=[];o=[];al=[];pr=[]
    for i,(s,a,Y,t) in zip(J,Z): w=a+(U[i]-MU[i])@Y.T; f=th@s-w@R[i]; l=(w>s+TOL).any(1)|(w>U[i]+TOL).any(1); v.append((l|(f>t+TOL)).mean()); inf.append(l.mean()); o.append(f[~l]); al.append(th@s-np.minimum(np.minimum(w,s),U[i])@R[i]); pr.append(t)
    tail=lambda o:(o.mean(),np.quantile(o,.9),o[o>=np.quantile(o,.9)].mean()); o=np.concatenate(o); o=o if len(o) else np.array([np.nan]); return (np.mean(v),np.mean(inf))+tail(o)+tail(np.concatenate(al))+(np.mean(pr),np.array(v),np.array(pr))
def bis(f,a,b,m):
    for _ in range(m): q=(a*b)**.5; a,b=(q,b) if f(q)>0 else (a,q)
    return b
show=lambda nm,T,J:print(f'{nm:66s} violation {T[0]:.3f} | feasible draws: average {T[2]:.1f} VaR90 {T[3]:.1f} CVaR90 {T[4]:.1f} | all draws: {T[5]:.1f} {T[6]:.1f} {T[7]:.1f} | promise {T[8]:.1f} | risk in the 20% least profitable contexts {T[9][np.argsort(-P0[J])[:max(1,len(J)//5)]].mean():.2f}  [{time.process_time()-t0:.0f}s]',flush=True)
ALL=np.arange(M); rs=np.round(np.arange(1.,3.61,.2),2); ZG=[[onesize(i,r,False) for i in ALL] for r in rs]; VG=[]; PG=np.array([[z[3] for z in Z] for Z in ZG])
for Z in ZG: VG.append(score(Z,ALL)[9])
VG=np.array(VG); P0=PG[6]                                                                              # sizes x contexts
def one(J,m=8): f=lambda q:score([onesize(i,q,False) for i in J],J)[0]-.1; r=bis(f,1.2,4,m); Z=[onesize(i,r,False) for i in J]; return r,Z,score(Z,J)
def price(J):                                                                                          # size by context on the grid, one price of risk, risk per context at most 30%
    def pick(k_): A=PG[:,J]+k_*VG[:,J]+1e6*(VG[:,J]>.3); return A.argmin(0)
    ka=bis(lambda q:VG[pick(q),J].mean()-.1,3,3000,18); g=pick(ka); return ka,rs[g],[ZG[a_][i] for a_,i in zip(g,J)]
lo=np.argsort(-P0)[:M//5]
if 'A' in PARTS:
    print(f'A. {M} contexts'); r,Z,T=one(ALL,7); show(f'one size {r:.2f}, as in the paper',T,ALL)
    i0=[np.sqrt((R[i]@o[2])@SIG[i]@(R[i]@o[2])) for i,o in enumerate(Z)]; print(f'   spread of revenue under the sales rule, largest over contexts: {max(i0):.4f}; lowest demand in the set negative for {100*np.mean(MU-r*SD<0):.0f}% of shops and contexts; promise 10/50/90% over contexts {np.round(np.quantile(T[10],[.1,.5,.9]))}')
    d=np.array([(np.interp(1.8,rs,PG[:,i])-np.interp(2.6,rs,PG[:,i]))/(np.interp(1.8,rs,VG[:,i])-np.interp(2.6,rs,VG[:,i])) for i in ALL]); lo=np.argsort(-P0)[:M//5]; print(f'   price of risk implied by one size (cost saved per unit of violation, sizes 1.8 to 2.6): median {-np.median(d[lo]):.0f} in the 20% least profitable contexts, {-np.median(np.delete(d,lo)):.0f} elsewhere')
    ka,rr,Z=price(ALL); show(f'sizes by context, one price of risk {ka:.0f}',score(Z,ALL),ALL); print(f'   size, median: {np.median(rr[lo]):.2f} in the 20% least profitable contexts, {np.median(np.delete(rr,lo)):.2f} elsewhere')
    def two(r1):
        def f(q): rr=np.full(M,q); rr[lo]=r1; return score([onesize(i,rr[i],False) for i in ALL],ALL)[0]-.1
        r2=bis(f,1.2,4,6); rr=np.full(M,r2); rr[lo]=r1; Z=[onesize(i,rr[i],False) for i in ALL]; show(f'TEST: size {r1} in the 20% least profitable contexts, {r2:.2f} elsewhere',score(Z,ALL),ALL)
    two(1.5); two(1.3)
J=np.argsort(P0)[((np.arange(M0)+.5)/M0*M).astype(int)]; print(f'B. {M0} of these contexts, spread evenly over the order of the promise'); r,Z,T=one(J); show(f'one size {r:.2f}',T,J); ka,rr,Z=price(J); show(f'sizes by context, one price of risk {ka:.0f}',score(Z,J),J); bx=[None]
for gam,nm in ((1.,'promise + average'),(0.,'promise only')) if 'B' in PARTS else ():
    def f(q): bx[0]=[ideal(i,q,gam) for i in J]; return score(bx[0],J)[0]-.1
    ka=bis(f,(1+gam)*60,(1+gam)*600,5); f(ka); show(f'ideal rule for {nm}, excess form, price of risk {ka:.0f}',score(bx[0],J),J)
if 'D' in PARTS:
    r_=one(ALL,7)[0]; w=np.zeros((M,2*n)); pp=np.zeros((M,2*n))
    for i in ALL:
        s_,a_,Y_,t_,y=onesize(i,r_,False,True); W_=a_+(U[i]-MU[i])@Y_.T; y=y[1:]                                # rows in the order w_l <= s_l, w_l <= u_l ; the promise row carries no uncertainty
        for l in range(n):
            for lo,(g_,G_) in enumerate(((W_[:,l]-s_[l],Y_[l]),(W_[:,l]-U[i][:,l],Y_[l]-np.eye(n)[l]))):
                sd=np.sqrt(G_@SIG[i]@G_); j=2*l+lo
                if sd<.05: continue
                p0,p1=(g_>0).mean(),(g_>-.3*sd).mean(); pp[i,j]=p0; w[i,j]=max(y[j],0)*sd/(np.log(p1/p0)/.3 if p1>1.05*p0>0 else 2.6)                          # 2.6: normal hazard at this size, for rows with too few failures
    kl=lambda a,b:float((a[a>0]*np.log(a[a>0]/np.maximum(b[a>0],1e-5))).sum()); q_,P_=w/w.sum(),pp/pp.sum(); Wt=w.sum()/M; a_,b_=kl(q_.ravel(),P_.ravel()),kl(q_.sum(1),P_.sum(1)); print(f'D. formula for the promise, {M} contexts: W {Wt:.2f} x KL {a_:.3f} (between contexts {b_:.3f}, between rows {a_-b_:.3f}) = {Wt*a_:.2f}, that is {100*Wt*a_/abs(P0.mean()):.2f}% of the promise ; share of price on rows w <= s: {100*w[:,::2].sum()/w.sum():.0f}%, of risk: {100*pp[:,::2].sum()/pp.sum():.0f}%',flush=True)
Z1=[onesize(i,r,False) for i in J]; one_=score(Z1,J)
for gam,nm in ((1.,'promise + average'),(0.,'promise only')) if 'C' in PARTS else ():
    def f(q): bx[0]=[count(i,q,gam,z)[:4] for i,z in zip(J,Z1)]; return score(bx[0],J)[0]-.1
    ka=bis(f,(1+gam)*45,(1+gam)*140,4); f(ka); T=score(bx[0],J); show(f'C. ideal rule for {nm}, counted violations, price of risk {ka:.0f}',T,J)
    av=lambda Z:np.array([th@s_-np.minimum(np.minimum(a_+(U[i]-MU[i])@Y_.T,s_),U[i]).mean(0)@R[i] for i,(s_,a_,Y_,t_) in zip(J,Z)]); g_=av(Z1)-av(bx[0]); print('   average cost on all draws, one size minus this rule, contexts from most to least profitable:',np.round(g_,1),' violation:',np.round(T[9],2),' promise, same order:',np.round(one_[10]-T[10],1),flush=True)
if 'E' in PARTS:                                                                                       # the two ideal rules for promise + average again, on 100 contexts, at the prices found in B and C ; one size calibrated to the same violation
    J2=np.argsort(P0)[((np.arange(100)+.5)/100*M).astype(int)]
    for nm,Z in (('counted violations, price 183',[count(i,183,1.,onesize(i,2.16,False))[:4] for i in J2]),('excess form, price 353',[ideal(i,353,1.) for i in J2])):
        T=score(Z,J2); q=bis(lambda q:score([onesize(i,q,False) for i in J2],J2)[0]-T[0],1.2,4,9); show(f'E. one size {q:.2f}, 100 contexts, same violation as the next rule',score([onesize(i,q,False) for i in J2],J2),J2); show(f'E. ideal rule, promise + average, {nm}',T,J2)
print('Paper, Table 1, N=300, feasible draws: Oracle violation .0896 average -456.8 VaR90 -275.4 CVaR90 -207.1 ; LRO (oracle) .0964 -466.1 -315.9 -250.2')
print(f'{time.process_time()-t0:.1f}s of CPU')
