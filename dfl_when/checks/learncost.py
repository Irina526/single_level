# usage: python learncost.py ; checks Theorem 6 of ../theory_when.md: when does learning the split from n samples beat one size? A few seconds of CPU.
# L=5 separate limits, fixed prices g, independent errors with equal tails, total risk eps=10%. One size = equal protection. Learned = limit l gets the empirical quantile at risk eps*q_l (q = best shares), no tail shape assumed.
# Both are rescaled by ONE factor to the same true total risk, so only the split differs. The k-th largest of n errors has true tail probability Beta(k, n+1-k), so no samples need to be drawn or sorted.
import os; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, time
from scipy.special import ndtr, ndtri
t0=time.process_time(); rng=np.random.default_rng(0); eps,L,R=.1,5,4000
dist={'exponential':(lambda s:np.exp(-s),lambda p:-np.log(p),lambda s:np.ones_like(s)),'normal':(lambda s:ndtr(-s),lambda p:-ndtri(p),lambda s:np.exp(-s*s/2)/np.sqrt(2*np.pi)/ndtr(-s))}
def rescale(M,T):
    lo,hi=np.full(len(M),.3),np.full(len(M),4.)
    for _ in range(30): m=(lo+hi)/2; big=T(m[:,None]*M).sum(1)>eps; lo,hi=np.where(big,m,lo),np.where(big,hi,m)
    return hi
for nm,(T,Q,haz) in dist.items():
    for g in (np.array([1.25,1.1,1.,.9,.75]),np.array([1.8,1.4,1.,.6,.2])):
        s0=Q(np.full(L,eps/L)); w=g/haz(s0); W=w.sum(); q=w/W; KL=(q*np.log(q*L)).sum(); p=q*eps
        for _ in range(60): wl=g/haz(Q(p)); p=.5*p+.5*eps*wl/wl.sum()      # best split at fixed prices
        bst=g@Q(p); one=g@s0; nst=(L-1)/(2*eps*KL)
        print(f'{nm} tails, prices {g}: KL {KL:.4f}. One size loses {100*(one/bst-1):.2f}% (formula {100*W*KL/bst:.2f}%). Predicted crossing: {nst*eps:.0f} violations, n* = {nst:.0f}')
        for f in (.25,.5,1,2,4):
            n=int(round(f*nst)); k=(n+1)*p; M=np.maximum(Q(rng.beta(k,n+1-k,size=(R,L))),.05); c=(rescale(M,T)[:,None]*M)@g; se=c.std()/R**.5
            print(f'     n = {f:4.2f} n* ({n*eps:5.0f} violations): learned split loses {100*(c.mean()/bst-1):.2f}% +- {100*se/bst:.2f} (formula {100*W*(L-1)/(2*n*eps)/bst:.2f}%) -> {"learned" if c.mean()<one else "one size"} is better')
print(f'{time.process_time()-t0:.1f}s of CPU')
