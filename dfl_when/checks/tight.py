# usage: python tight.py ; checks Theorems 2 and 3 of ../theory_when.md on random linear programs: 3 decisions with upper bounds, 3 uncertain limits, independent normal errors, exact joint violation 10%. A few seconds of CPU.
# formula: W*KL(price share||risk share) with the solver's dual, and with the optimal dual at the slack vector that makes it smallest (a small convex problem).
# one size: smallest common protection whose decision breaks a limit with probability 10%. best: the joint chance-constrained optimum. Loss is a share of the cost of protection (value without protection minus value with one size).
import os; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, time
from scipy.optimize import linprog, minimize
from scipy.special import ndtr, log_ndtr
t0=time.process_time(); rng=np.random.default_rng(3); eps=.1; pdf=lambda s:np.exp(-s*s/2)/np.sqrt(2*np.pi); rows=[]
for trial in range(120):
    n=L=3; A=rng.uniform(0,1,(L,n))*(rng.random((L,n))<.6)+np.eye(L)*rng.uniform(.3,1,L); sig=rng.uniform(.2,.6,L); c=rng.uniform(.2,2,n); ub=rng.uniform(.5,3,n); b=A@ub*rng.uniform(.55,1.3,L)+.5
    def lp(r): q=linprog(-c,A_ub=A,b_ub=b-r*sig,bounds=list(zip([0]*n,ub)),method='highs'); return q.x,-q.ineqlin.marginals
    slack=lambda z:(b-A@z)/sig; viol=lambda z:1-np.exp(log_ndtr(slack(z)).sum())
    zn,_=lp(0.); lo,hi=-1.,4.
    if viol(zn)<=eps or (b-hi*sig).min()<0: rows.append((0,0,0,0)) if viol(zn)<=eps else None; continue
    for _ in range(22):
        m=(lo+hi)/2
        if viol(lp(m)[0])>eps: lo=m
        else: hi=m
    z0,y=lp(hi); s=slack(z0); k=int((s<hi+1e-5).sum()); prot=c@zn-c@z0
    f=minimize(lambda z:-c@z,z0*.999,jac=lambda z:-c,bounds=list(zip([0]*n,ub)),constraints={'type':'ineq','fun':lambda z:log_ndtr(slack(z)).sum()-np.log(1-eps),'jac':lambda z:-(pdf(slack(z))/ndtr(slack(z))/sig)@A},method='SLSQP',options=dict(ftol=1e-13,maxiter=300))
    if not f.success or viol(f.x)>eps+1e-7: continue
    p=ndtr(-s); w=y*sig*p/pdf(s); W=w.sum(); q=w/W; KL=(q[q>0]*np.log(q[q>0]/(p/p.sum())[q>0])).sum(); 
    u=sig*p/pdf(s); pi=p/p.sum(); F=lambda y_:(lambda w_:float((w_*np.log(np.maximum(w_,1e-300)/(w_.sum()*pi))).sum()))(np.maximum(y_,0)*u+1e-15)
    at0,atu=z0<1e-7,z0>ub-1e-7; mid=~(at0|atu); M=A.T; cons=[{'type':'eq','fun':lambda y_:(c-M@y_)[mid]}]*bool(mid.any())+[{'type':'ineq','fun':lambda y_:(c-M@y_)[atu]}]*bool(atu.any())+[{'type':'ineq','fun':lambda y_:-(c-M@y_)[at0]}]*bool(at0.any())
    bestF=W*KL
    for st in (y,y+.05*y.max(),np.full(L,y.mean())):
        h=minimize(F,np.maximum(st,1e-6),bounds=[(0,None)]*L,constraints=cons,method='SLSQP',options=dict(ftol=1e-12,maxiter=200))
        r_=c-M@h.x
        if h.x.min()>-1e-9 and (not mid.any() or abs(r_[mid]).max()<1e-6) and (not atu.any() or r_[atu].min()>-1e-6) and (not at0.any() or r_[at0].max()<1e-6): bestF=min(bestF,F(h.x))
    rows.append((k,(c@f.x-c@z0)/prot,W*KL/prot,max(bestF,0)/prot))
R=np.array(rows,float); print('tight uncertain limits | problems | loss of one size: smallest, median, largest | problems with loss under 1e-6 | formula, solver dual: median | formula, best dual: median, problems under 1e-6')
for k in range(4):
    r=R[R[:,0]==k]
    if len(r): print(f'   {k} | {len(r):3d} | {r[:,1].min():.6f} {np.median(r[:,1]):.4f} {r[:,1].max():.4f} | {(r[:,1]<1e-6).sum():3d} | {np.median(r[:,2]):.4f} | {np.median(r[:,3]):.4f}, {(r[:,3]<1e-6).sum()}')
for nm,j in (('solver dual',2),('best dual',3)):
    r=R[(R[:,0]>=1)&(R[:,1]>1e-4)]; x=r[:,1]/np.maximum(r[:,j],1e-12); print(f'   {nm}: all {len(r)} problems with a real loss: true loss / formula, median {np.median(x):.2f}, 10% to 90%: {np.quantile(x,.1):.2f} to {np.quantile(x,.9):.2f}; correlation {np.corrcoef(r[:,1],r[:,j])[0,1]:.3f}')
print(f'{time.process_time()-t0:.1f}s of CPU')
