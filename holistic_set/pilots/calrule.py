# usage: python calrule.py ; checks Proposition 7 of theory.md (size calibrated from the largest violating size of each pair) on small whole-number packing problems, solved by listing all decisions.
# Group 1 has twice the spread the set assumes, so one size calibrated on everybody hides a bad group. About 10 seconds, one thread.
import os; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, itertools, math, time
t0=time.time(); rng=np.random.default_rng(0); J,L,eps,N=7,2,.1,20000
Z=np.array(list(itertools.product([0,1],repeat=J)),float); rho=np.linspace(0,4,21); m=len(rho)+1   # size m-1 = "do nothing", which never violates
W=rng.uniform(.5,1.5,(L,J)); V=np.zeros((N,m),bool); grp=rng.integers(0,2,N)
for i in range(0,N,1000):
    n=1000; g=grp[i:i+n]; A=W*rng.uniform(.7,1.3,(n,L,J)); c=rng.uniform(.5,1.5,(n,J)); b=.5*A.sum(2); sd=.2*A
    U=A+sd*(1+g)[:,None,None]*rng.standard_normal((n,L,J)); val=c@Z.T; need=A@Z.T; buf=np.sqrt(sd**2@Z.T); brk=(U@Z.T>b[:,:,None]+1e-9).any(1)
    for k,r in enumerate(rho):
        ok=(need+r*buf<=b[:,:,None]+1e-9).all(1); V[i:i+n,k]=brk[np.arange(n),np.where(ok,val,-1).argmax(1)]
S=np.where(V.any(1),m-1-V[:,::-1].argmax(1),-1)                      # index of the largest violating size, -1 if none
jump=np.mean([(~v[:s]).any() for v,s in zip(V,S) if s>=0]); print(f'pairs that violate at some size: {np.mean(S>=0):.2f}; of these, share that jump (safe at a smaller size): {jump:.2f}')
def rule(pool,test,n,T=20000):
    k=math.ceil((1-eps)*(n+1)-1e-9); t=rng.choice(test,T)
    if k>n: return np.mean(V[t,m-1]),np.full(T,m-1)
    j=np.sort(S[rng.choice(pool,(T,n))],1)[:,k-1]+1; return np.mean(V[t,j]),j
def scan(pool,test,n,T=4000):
    out=[]
    for _ in range(T):
        p=V[rng.choice(pool,n)].mean(0); j=m-1
        while j>0 and p[j-1]<=eps: j-=1
        out.append(V[rng.choice(test),j])
    return np.mean(out)
a=np.arange(N); g0,g1=a[grp==0],a[grp==1]
print('n  | rule of Prop. 7: all, group 0, group 1 | one size per group: group 0, group 1 | simple scan: all     (target .100, standard error about .002, scan .005)')
for n in (8,9,19,50,200): print(f'{n:3d} | {rule(a,a,n)[0]:.3f} {rule(a,g0,n)[0]:.3f} {rule(a,g1,n)[0]:.3f} | {rule(g0,g0,n)[0]:.3f} {rule(g1,g1,n)[0]:.3f} | {scan(a,a,n):.3f}')
print(f'{time.time()-t0:.0f}s')
