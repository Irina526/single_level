# usage: nice -n 19 python lro_newsvendor.py ; how much can ANY set gain over the one-size set in the newsvendor of the LRO paper, if both know the true distribution? No training, no data.
# Same data process as the paper (eq. news_intro_dgp, constants copied from data_continuous.py); demand u_i = max(0, N(m_i(x), 1)). Contexts with b1 + b2 > 1 are left out (b_i = 1 - k_i/p_i), see the first printed line.
# With b1 + b2 <= 1 every set gives z_i = lowest demand of product i in the set and t = -(p-k)'z (Example 1 in theory_general.md). So a set is a choice of z(x), and V(x) = P(u_i < z_i for some i).
# One size: z_i = max(0, m_i - rho). Best: for a price of risk kappa minimize cost + kappa V in every context on a fine grid (exact up to the grid), kappa set by the target. No context may violate more than CAP.
import os,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'; os.environ['VECLIB_MAXIMUM_THREADS']='1'
import numpy as np; from scipy.special import ndtr,ndtri; t0=time.process_time(); M=1000; CAP=.3; rng=np.random.RandomState(1)
k=np.maximum(.5,np.array([4.,5.])+rng.normal(0,1.5,(2*M,2))); p=k+abs(rng.normal(0,1.5,(2*M,2))); ok=(1-k/p).sum(1)<=1; print(f'contexts with b1 + b2 <= 1: {100*ok.mean():.1f}%'); k,p=k[ok][:M],p[ok][:M]; c=p-k
s=-.2*p-.1*k; sm,ss,sp=np.array([-1.4429,-1.7400]),np.array([.4794,.4852]),np.array([.808231,.805512]); m=np.array([3.,4.])+s+3.6*ss*(np.logaddexp(0,(s-sm)/ss)-sp)
pdf=lambda x:np.exp(-x*x/2)/np.sqrt(2*np.pi); PHI=lambda x:x*ndtr(x)+pdf(x); short=lambda z,m:PHI(z-m)-PHI(-m)                                                                  # E (z-u)^+ for z >= 0
def cost(z,g,i=None): a=slice(None) if i is None else i; return -(1+g)*c[:,a]*z+g*p[:,a]*short(z,m[:,a])
risk=lambda z,m:np.where(z>0,ndtr(z-m),0.); joint=lambda z:1-(1-risk(z,m)).prod(1); one=lambda r:np.maximum(0,m-r)
def bis(f,a,b,n=60):                                                                                                                                                            # f decreasing
    for _ in range(n): q=.5*(a+b); a,b=(q,b) if f(q)>0 else (a,q)
    return b
S=np.r_[np.linspace(ndtri(1-CAP),4,170)]; ZZ=[np.c_[np.zeros(M),np.maximum(0,m[:,[i]]-S)] for i in (0,1)]; RR=[risk(ZZ[i],m[:,[i]]) for i in (0,1)]
def best(kap,g,cap=CAP):                                                                                                                                                       # minimize cost + kappa V over z in every context
    z=np.empty((M,2)); gap=np.empty(M)
    for a in range(0,M,100):
        I=slice(a,a+100); C=[-(1+g)*c[I][:,[i]]*ZZ[i][I]+g*p[I][:,[i]]*short(ZZ[i][I],m[I][:,[i]]) for i in (0,1)]; V=1-(1-RR[0][I])[:,:,None]*(1-RR[1][I])[:,None,:]
        F=C[0][:,:,None]+C[1][:,None,:]+kap*V; F[V>cap+1e-12]=np.inf; j=F.reshape(len(F),-1).argmin(1); r=np.arange(len(F)); z[I]=np.c_[ZZ[0][I][r,j//F.shape[2]],ZZ[1][I][r,j%F.shape[2]]]; gap[I]=F.reshape(len(F),-1)[r,j]
    return z,gap
U=np.maximum(0,m[:,None,:]+np.random.RandomState(2).normal(size=(M,300,2)))
def real(z): f=(k*z).sum(1)[:,None]-(p[:,None,:]*np.minimum(z[:,None,:],U)).sum(2); q=np.quantile(f,.9); return f.mean(),q,f[f>=q].mean()                                         # average cost, VaR90, CVaR90 as in the paper
print('\nA. Target 10% on average over contexts (the comparison in the paper). gam = weight of the average cost.')
for g in (0.,1.):
    r=bis(lambda r:joint(one(r)).mean()-.1,.5,3); z0=one(r); V0=joint(z0); H0=cost(z0,g).sum(1); R=risk(z0,m); on=z0>0; w=np.where(on,((1+g)*c-g*p*R)*R/pdf(r),0.); W=w.sum(1).mean(); lg=lambda a:np.log(np.maximum(a,1e-300)); P=R.sum(1).mean()
    Wx,Px=w.sum(1),R.sum(1); inn=(w*(lg(w)-lg(Wx)[:,None]-lg(R)+lg(Px)[:,None])).sum(1).mean(); out=(Wx*(lg(Wx/W)-lg(Px/P))).mean(); ka=bis(lambda q:joint(best(q,g)[0]).mean()-.1,.1,200,16); z1,F=best(ka,g); H1=cost(z1,g).sum(1); V1=joint(z1)
    gap=(H0+ka*V0-F).mean(); print(f'gam={g:.0f}: size {r:.2f}; one size E cost {H0.mean():.3f}; best rule {H1.mean():.3f} at price of risk {ka:.1f}; GAIN {H0.mean()-H1.mean():.3f} = {100*(H0-H1).mean()/abs(H0.mean()):.1f}% ; average gap at that price (Theorem 11) {gap:.3f}'+(f'; formula W KL {inn+out:.3f} = {inn:.3f} between products + {out:.3f} between contexts' if g==0 else ' ; formula not used, some prices are negative'))
    print(f'       implied price of risk of one size, 10/50/90% quantiles over products and contexts: {np.round(np.quantile((w[on]/R[on]),[.1,.5,.9]),1)} ; violation per context, 10/50/90%: one size {np.round(np.quantile(V0,[.1,.5,.9]),3)}, best {np.round(np.quantile(V1,[.1,.5,.9]),3)}; products not ordered: {100*(z0<=0).mean():.0f}% , {100*(z1<=0).mean():.0f}%')
    for nm,z in (('one size',z0),('best    ',z1)): a=real(z); print(f'       {nm}: average cost {a[0]:.3f}, VaR90 {a[1]:.3f}, CVaR90 {a[2]:.3f}, promised cost {-(c*z).sum(1).mean():.3f}, violation {joint(z).mean():.3f}')
b_=c/p; ex=lambda th,g:np.maximum(0,m+ndtri(np.clip((1+g)*b_*th/(1+g*th),1e-12,.5)))                                                                                                 # minimize cost + E excess / th: P(short of i) = (1+g) b_i th / (1 + g th)
for g in (0.,1.):
    th=bis(lambda q:.1-joint(ex(q,g)).mean(),.001,3); z=ex(th,g); a=real(z); print(f'excess form (as in training), gam={g:.0f}: average cost {a[0]:.3f}, VaR90 {a[1]:.3f}, CVaR90 {a[2]:.3f}, promised cost {-(c*z).sum(1).mean():.3f}, violation {joint(z).mean():.3f}')
print('\nB. Target 10% in every context.')
Rg=np.linspace(0,.1,801); R2=1-.9/(1-Rg); rr=np.linspace(.3,3,2701); rho=np.empty(M)
for a in range(0,M,100): I=slice(a,a+100); zz=np.maximum(0,m[I][:,None,:]-rr[None,:,None]); rk=np.where(zz>0,ndtr(zz-m[I][:,None,:]),0); ok2=1-(1-rk).prod(2)<=.1; rho[I]=rr[ok2.argmax(1)]
for g in (0.,1.):
    z0=np.maximum(0,m-rho[:,None]); H0=cost(z0,g).sum(1); top=m+ndtri(np.minimum(1-1e-9,2*c/p)) if g else m+9
    za=np.minimum(np.maximum(0,m[:,[0]]+ndtri(np.maximum(Rg,1e-12))),np.maximum(0,top[:,[0]])); zb=np.minimum(np.maximum(0,m[:,[1]]+ndtri(np.maximum(R2,1e-12))),np.maximum(0,top[:,[1]])); C=cost(za,g,[0])+cost(zb,g,[1]); H1=C.min(1)
    print(f'gam={g:.0f}: one size {H0.mean():.3f}, best {H1.mean():.3f}, GAIN {(H0-H1).mean():.3f} = {100*(H0-H1).mean()/abs(H0.mean()):.1f}%; contexts with a gain above 0.1%: {100*((H0-H1)>1e-3*abs(H0)+1e-9).mean():.0f}%')
print(f'{time.process_time()-t0:.1f}s of CPU')
