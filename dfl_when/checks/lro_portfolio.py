# usage: nice -n 19 python lro_portfolio.py [contexts] ; the portfolio example of the LRO paper (n=10, k=3). How much can ANY rule gain over the one-size ellipsoid if both know the true distribution? No training.
# Same generator and budgets as the paper (../../holistic_set/pilots/data_sector.py, port.py). Joint violation of 14 uncertain rows (promise t, 3 sector budgets, 10 stock budgets) under the true clipped log-normal returns.
# Theorem 11: for a common price of risk kappa minimize  h(z) + kappa V(z)  in every context. Goals: A h = t ; B h = t + average cost ; C h = average cost, promise not counted ; D as B, but V = expected excess of the worst row (the CVaR form used in training).
# E as D, with the threshold alpha of the CVaR constraint used in training: V = expected excess of the worst row over alpha, alpha and kappa chosen so that the joint CVaR is 0 and the joint violation is 10%.
# V is a sample average over S draws, smoothed with width .15 standard deviations, minimized by SLSQP from the one-size decision (local optimum). kappa and all scores use S fresh draws. Target: 10% joint violation on average over contexts.
import os,sys,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'; os.environ['VECLIB_MAXIMUM_THREADS']='1'; sys.dont_write_bytecode=True; import warnings; warnings.filterwarnings('ignore')
sys.path.insert(0,os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../holistic_set/pilots')))
from port import *; from scipy.special import ndtr,log_ndtr; from scipy.optimize import minimize; torch.set_num_threads(1); t0=time.process_time()
M=int(sys.argv[1]) if len(sys.argv)>1 else 40; S=1000; CAP=.3; HW=.15; X=dgp.sample_context(M,generator=torch.Generator().manual_seed(77)); B,C=[a.numpy() for a in dgp.moments(X)]; Q=[root(c) for c in C]
lm,lc=[a.numpy() for a in dgp._link_moments(X)]; rng=np.random.RandomState(5); draw=lambda i:np.clip(np.exp(lm[i]+rng.normal(size=(S,n))@np.linalg.cholesky(lc[i]).T)-1,-1,3); U=[draw(i) for i in range(M)]; UT=[draw(i) for i in range(M)]
K=np.zeros((n+k+1,n)); K[0]=1; K[1:k+1]=SM.T; K[k+1:]=np.eye(n); bud=np.r_[0,bs,ba]; pdf=lambda s:np.exp(-s*s/2)/np.sqrt(2*np.pi)
def one(i,r): o=robust(B[i],Q[i],r,np.full(k,r),np.full(n,r)); return np.maximum(o[0],0),o[1],np.r_[1.,np.maximum(o[2],0)],o[3]
def opt(i,kap,goal,v0,sm=.004,al=0.):                                                                       # v = (z, L)
    a,g,first=dict(A=(1,0,0),B=(1,1,0),C=(0,1,1),D=(1,1,0),E=(1,1,0))[goal]; Ui=U[i]; rows=np.arange(first,n+k+1)
    def V(v):
        z=np.maximum(v[:n],1e-7); Z=K[rows]*z; CZ=Z@C[i]; sd=np.sqrt((CZ*Z).sum(1)); G=-Ui@Z.T-bud[rows]                                    # S x rows
        if first==0: G[:,0]-=v[n]
        if goal in 'DE':                                                                               # expected excess of the worst row, smooth max and smooth positive part
            m=G.max(1,keepdims=True); e=np.exp((G-m)/sm); se=e.sum(1,keepdims=True); mx=m[:,0]+sm*np.log(se[:,0])-al; pr=1/(1+np.exp(-mx/sm)); val=(sm*np.logaddexp(0,mx/sm)).mean()*10; wt=e/se*pr[:,None]*10/S
            gz=-((wt.T@Ui)*K[rows]).sum(0); return val,np.r_[gz,-wt[:,0].sum()]
        A=G/(HW*sd); lq=log_ndtr(-A); P=np.exp(lq.sum(1)); d=P[:,None]*np.exp(-A*A/2-lq)/np.sqrt(2*np.pi)/S                                  # dV/dA
        gz=((-(d/(HW*sd)).T@Ui)*K[rows]).sum(0)-(((d*A).sum(0)/sd**2)[:,None]*CZ*K[rows]).sum(0); return 1-P.mean(),np.r_[gz,-(d[:,0]/(HW*sd[0])).sum() if first==0 else 0.]
    def F(v): val,gr=V(v); return (a*v[n]-g*B[i]@v[:n]+kap*val)/.05,(np.r_[-g*B[i],a]+kap*gr)/.05
    con=[dict(type='eq',fun=lambda v:v[:n].sum()-1,jac=lambda v:np.r_[np.ones(n),0.])]; bd=[(0,1)]*n+[(-.5,1)]; r=minimize(F,v0,jac=True,method='SLSQP',bounds=bd,constraints=con,options=dict(maxiter=60,ftol=1e-8))
    if goal not in 'DE' and V(r.x)[0]>CAP+.01: r=minimize(F,v0,jac=True,method='SLSQP',bounds=bd,constraints=con+[dict(type='ineq',fun=lambda v:CAP-V(v)[0],jac=lambda v:-V(v)[1])],options=dict(maxiter=60,ftol=1e-8))
    z=np.maximum(r.x[:n],0); z/=z.sum(); return z,r.x[n],r.x
def score(R,data,cert=True):                                                                          # violation, infeasible share, then average, VaR90, CVaR90 on feasible draws, promise, risk by context, the same three on all draws, worst row of every draw
    v=[];inf=[];o=[];all_=[];wr=[]
    for i,q in enumerate(R): z,L=q[0],q[1]; R_=data[i]*z; s_=(-R_@SM-bs)>1e-5; a_=(-R_-ba)>1e-5; l=s_.any(1)|a_.any(1); f=-R_.sum(1); b=(f>L+1e-5) if cert else np.zeros(S,bool); v.append((b|l).mean()); inf.append(l.mean()); o.append(f[~l]); all_.append(f); wr.append(np.maximum(np.maximum((-R_@SM-bs).max(1),(-R_-ba).max(1)),f-L))
    tail=lambda o:(o.mean(),np.quantile(o,.9),o[o>=np.quantile(o,.9)].mean()); return (np.mean(v),np.mean(inf))+tail(np.concatenate(o))+(np.mean([q[1] for q in R]),np.array(v))+tail(np.concatenate(all_))+(np.concatenate(wr),)
def bis(f,a,b,m):
    for _ in range(m): q=(a*b)**.5; a,b=(q,b) if f(q)>0 else (a,q)
    return b
show=lambda nm,T,R:print(f'{nm:58s} violation {T[0]:.3f} infeasible {T[1]:.3f} | feasible draws: average {T[2]:.4f} VaR90 {T[3]:.4f} CVaR90 {T[4]:.4f} | all draws: {T[7]:.4f} {T[8]:.4f} {T[9]:.4f} | promise {T[5]:.4f} | risk per context 10/90% {np.round(np.quantile(T[6],[.1,.9]),2)}',flush=True)
bx=[None]
def f(q): bx[0]=[one(i,q) for i in range(M)]; return score(bx[0],UT)[0]-.1
r=bis(f,.9,3,9); O=bx[0]; T=score(O,UT); show(f'one size {r:.2f} (budgets shrunk in {sum(o[3]<1 for o in O)} of {M} contexts)',T,O)
w=[];p=[]
for i,o in enumerate(O): Z=K*np.maximum(o[0],1e-9); sd=np.sqrt(((Z@C[i])*Z).sum(1)); be=bud.copy(); be[0]=o[1]; s=(be+Z@B[i])/sd; p.append(ndtr(-s)); w.append(o[2]*sd*ndtr(-s)/np.maximum(pdf(s),1e-300))
w=np.array(w); p=np.array(p); ip=(w/np.maximum(p,1e-300))[p>.5*ndtr(-r)]; print(f'   price share: promise {100*w[:,0].sum()/w.sum():.0f}%, sectors {100*w[:,1:k+1].sum()/w.sum():.0f}%, stocks {100*w[:,k+1:].sum()/w.sum():.0f}% ; share of the single risks: {100*p[:,0].sum()/p.sum():.0f}%, {100*p[:,1:k+1].sum()/p.sum():.0f}%, {100*p[:,k+1:].sum()/p.sum():.0f}% ; implied price of risk over tight rows, 10/50/90%: {np.round(np.quantile(ip,[.1,.5,.9]),2)}')
Wt=w.sum()/M; q_=w/w.sum(); p_=p/p.sum(); kl=lambda a,b:float((a[a>0]*np.log(a[a>0]/b[a>0])).sum()); print(f'   formula for the promise: W {Wt:.4f} x KL {kl(q_.ravel(),p_.ravel()):.2f} (between contexts {kl(q_.sum(1),p_.sum(1)):.2f}, between rows {kl(q_.ravel(),p_.ravel())-kl(q_.sum(1),p_.sum(1)):.2f}) = {Wt*kl(q_.ravel(),p_.ravel()):.4f} ; spread of the cost at the one-size decision, 10/50/90% over contexts: {np.round(np.quantile([np.sqrt(((o[0]@C[i])*o[0]).sum()) for i,o in enumerate(O)],[.1,.5,.9]),4)}')
for goal,nm in (('A','A. best for the promise t'),('B','B. best for promise + average (gamma = 1)'),('C','C. best for the average, promise not counted'),('D','D. promise + average, excess form of the constraint')):
    V0=[np.r_[o[0]/o[0].sum(),o[1]] for o in O]                                                         # always restart from the one-size decision: a warm start can stay stuck in a context that was given up
    def f(q): bx[0]=[opt(i,q,goal,V0[i]) for i in range(M)]; return score(bx[0],UT,goal!='C')[0]-.1
    ka=bis(f,.02,4,8); R=bx[0]; T=score(R,UT,goal!='C'); show(nm+f', price of risk {ka:.2f}',T,R)
def cv(al,ka):                                                                                       # returns joint violation and the root condition for alpha: P(worst row > alpha) (-alpha) = E(worst row - alpha)^+
    bx[0]=[opt(i,ka,'E',V0[i],al=al) for i in range(M)]; T=score(bx[0],UT); G=T[10]; return T,(G>al).mean(),np.maximum(G-al,0).mean()
al=-.01
for it in range(5):
    ka=bis(lambda q:cv(al,q)[0][0]-.1,.02,4,6); T,eta,ex=cv(al,ka); R=bx[0]; new=-ex/eta; print(f'   threshold {al:.4f}, price {ka:.2f}: P(worst row > threshold) {eta:.3f}, joint CVaR at that level {al+ex/eta:+.4f}',flush=True)
    if abs(al+ex/eta)<.0015: break
    al=.5*(al+new) if it else new
show(f'E. promise + average, CVaR as in training, level {eta:.2f}, price of risk {ka:.2f}',T,R)
print('Paper, Table port_n10, N=300: Oracle violation .1062 infeasible .0970 average -.0710 VaR90 .0643 CVaR90 .1037 ; LRO (oracle) .1090 .0980 -.0829 .0588 .1015'); print(f'{time.process_time()-t0:.1f}s of CPU')
