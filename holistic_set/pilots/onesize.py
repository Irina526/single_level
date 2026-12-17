# usage: python onesize.py ; checks Proposition 8 of theory.md (when equal protection is exactly right). Normal errors, constant spreads, union budget eps=10%. One thread, under a minute.
#  A: random linear programs; best split by tangent cuts of the tail, refined once around the first answer | B: k copies of a small whole-number system (two ways to run each unit, or off), solved exactly, spreads growing like k or like sqrt(k)
import os; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, time
from scipy.optimize import linprog
from scipy.stats import norm
t0=time.time(); rng=np.random.default_rng(1); eps=.1; T=norm.sf; dT=lambda s:-norm.pdf(s); s_lo=norm.isf(eps)
def capsplit(g):                                                           # cheapest split at fixed prices g: g_l = kappa * density(s_l), sum T(s_l) = eps
    lo,hi=-40.,40.; f=lambda k:np.where(g>1e-9,np.sqrt(np.maximum(-2*np.log(np.maximum(g,1e-300)*np.sqrt(2*np.pi))+2*k,s_lo**2)),40.)
    for _ in range(200):
        m=(lo+hi)/2; lo,hi=(m,hi) if T(f(m)).sum()>eps else (lo,m)
    return f(hi)
def cost(g,s): return np.where(g>1e-9,g*s,0).sum()
def lp(c,A,b,sig,s): r=linprog(-c,A_ub=A,b_ub=b-s*sig,bounds=[(0,9)]*len(c),method='highs'); return r.fun,-r.ineqlin.marginals,r.x
def best(c,A,b,sig):
    L,n=A.shape; grid=[np.linspace(s_lo,7,60)]*L
    for _ in range(3):
        R=[np.hstack([A,np.diag(sig),np.zeros((L,L))])]; h=[b]
        for l,P in enumerate(grid): M=np.zeros((len(P),n+2*L)); M[:,n+l]=dT(P); M[:,n+L+l]=-1; R.append(M); h.append(dT(P)*P-T(P))
        R.append(np.r_[np.zeros(n+L),np.ones(L)][None]); h.append([eps]); r=linprog(np.r_[-c,np.zeros(2*L)],A_ub=np.vstack(R),b_ub=np.concatenate(h),bounds=[(0,9)]*n+[(s_lo,7)]*L+[(0,None)]*L,method='highs')
        s=r.x[n:n+L]; w=.12 if _==0 else .006; grid=[np.unique(np.r_[np.linspace(s_lo,7,60),np.clip(np.linspace(s[l]-w,s[l]+w,41),s_lo,7)]) for l in range(L)]
    return r.fun,s,-r.ineqlin.marginals[-1]
print('A. type | LPs | saving minus cap, largest | lower bound minus saving, largest | cap=0: cases, largest saving | cap>.001: cases, smallest saving      (shares of the cost of protection)')
for kind in ('separate, equal prices','shared, equal prices','separate, random prices','shared, random prices'):
    q=[]
    for _ in range(50):
        L=4; n=4; sig=rng.uniform(.2,.6,L); s0=np.full(L,norm.isf(eps/L)); A=np.eye(4) if 'separate' in kind else rng.uniform(.05,.5,(L,n))+np.eye(4)
        b=A@rng.uniform(1,4,n)+s0*sig; y=.5/sig if 'equal' in kind else rng.uniform(.2,2,L); c=A.T@y                    # all limits tight at equal protection, with duals y
        C0,y1,_z=lp(c,A,b,sig,s0); g=y1*sig; CC=C0-lp(c,A,b,sig,0*s0)[0]; cap=g@s0-cost(g,capsplit(g)); Cb,sb,k=best(c,A,b,sig); q.append([(C0-Cb)/CC,cap/CC,k*(T(s0)-T(sb)-dT(sb)*(s0-sb)).sum()/CC])
    q=np.array(q); z=q[:,1]<1e-6; w=q[:,1]>1e-3; f=lambda m,h:f'{m.sum()}, {h(q[m,0]):.5f}' if m.any() else 'none'
    print(f'   {kind:24s}| {len(q)} | {(q[:,0]-q[:,1]).max():+.5f} | {(q[:,2]-q[:,0]).max():+.5f} | {f(z,np.max)} | {f(w,np.min)}')
print('B. k copies with whole numbers: loss of equal protection as a share of the cost of protection'); K=(20,320,5120,81920,327680)
A=np.array([[1.,.1],[.1,1.]]); b=np.array([.45,.35]); sig=np.array([.04,.08]); s0=np.full(2,norm.isf(eps/2)); Al=np.vstack([A,np.ones(2)])
for name,y in (('equal prices',np.array([2.,1.])),('unequal prices',np.array([2.,.15]))):
    c=A.T@y; V=lambda s:(lambda r:-r.fun if r.status==0 else -np.inf)(linprog(-c,A_ub=Al,b_ub=np.r_[b-s*sig,1],method='highs')); p=np.linspace(s_lo+1e-6,5,400); g=-linprog(-c,A_ub=Al,b_ub=np.r_[b,1],method='highs').ineqlin.marginals[:2]*sig
    lim=(max(V(np.array([u,norm.isf(eps-T(u))])) for u in p)-V(s0))/(V(0*s0)-V(s0)); lim2=(g@s0-cost(g,capsplit(g)))/(g@s0); o=[]
    for k in K:
        i=np.arange(k+1); lo0=np.full(k+1,-1); slack=lambda j,h:(k*b-np.stack([i,j],1)@A.T)/(h*sig)
        def top(ok):                                                       # for every i the largest j with i+j<=k that is allowed (more units use more of both limits, so bisection is exact)
            lo,hi=lo0.copy(),k-i+1
            while (hi-lo>1).any(): m=(lo+hi)//2; y_=ok(m); lo,hi=np.where(y_,m,lo),np.where(y_,hi,m)
            return (i*c[0]+lo*c[1])[lo>=0].max()
        for h in (k,np.sqrt(k)): one=top(lambda j:(slack(j,h)>=s0-1e-9).all(1)); o.append((top(lambda j:T(slack(j,h)).sum(1)<=eps+1e-12)-one)/(top(lambda j:(slack(j,h)>=-1e-9).all(1))-one))
    print(f'   {name}, dual times spread = {np.round(g,3)}'); print('     spreads like k      : '+'  '.join(f'k={k}: {a:.3f}' for k,a in zip(K,o[::2]))+f'  | limit in (c): {lim:.3f}'); print('     spreads like sqrt(k): '+'  '.join(f'k={k}: {a:.3f}' for k,a in zip(K,o[1::2]))+f'  | limit in (d): {lim2:.3f}')
print(f'{time.time()-t0:.0f}s')
