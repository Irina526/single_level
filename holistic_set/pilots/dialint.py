# Integer version of dial2.py: z binary. Equal protection calibrated to 10% true joint violation; certificate = LP prices + integrality gap (valid bound); truth = best split by one MILP (tangent model of -log Phi, outer approximation, so its bound is an upper bound on the best split).
import sys,pickle,os,time
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds,brentq
from scipy.stats import norm
from dial_core import *
T0=time.time(); fn='dialint.pkl'; R=pickle.load(open(fn,'rb')) if os.path.exists(fn) else {}; GR=np.r_[np.linspace(1.28,2.4,15),np.linspace(2.5,4.5,9)]
def ip(v,A,rhs,tl=8):
    r=milp(-v,constraints=LinearConstraint(A,-np.inf,rhs),integrality=np.ones(len(v)),bounds=Bounds(0,1),options=dict(mip_rel_gap=5e-4,time_limit=tl)); return -r.fun,np.round(r.x),-r.mip_dual_bound
def bestsplit(v,A,b,sg,tl=20):
    nv=len(v); d=norm.pdf(GR)/norm.cdf(GR); M=np.zeros((L*len(GR),nv+2*L)); h=np.zeros(L*len(GR))
    for l in range(L): r=slice(l*len(GR),(l+1)*len(GR)); M[r,nv+l]=-d; M[r,nv+L+l]=-1; h[r]=np.log(norm.cdf(GR))-d*GR
    AA=np.vstack([np.c_[A,np.diag(sg),np.zeros((L,L))],M,np.r_[np.zeros(nv+L),np.ones(L)][None]]); hh=np.concatenate([b,h,[-np.log(1-eps)]]); r=milp(np.r_[-v,np.zeros(2*L)],constraints=LinearConstraint(AA,-np.inf,hh),integrality=np.r_[np.ones(nv),np.zeros(2*L)],bounds=Bounds(np.r_[np.zeros(nv),np.full(L,norm.ppf(1-eps)),np.zeros(L)],np.r_[np.ones(nv),np.full(L,6.),np.full(L,5.)]),options=dict(mip_rel_gap=1e-3,time_limit=tl)); return -r.fun,np.round(r.x[:nv]),-r.mip_dual_bound
for seed in range(5):
    for q in (1,5,10):
        for h in (0.,1.,2.):
            if (q,h,seed) in R: continue
            if time.time()-T0>125: pickle.dump(R,open(fn,'wb')); print('partial',len(R)); sys.exit(3)
            v,A,b,sg=inst(q,h,seed); lo,hi=.8,2.6; best=None
            for _ in range(7):                                                       # smallest equal size whose decision violates at most 10%
                r=(lo+hi)/2; V,z,_=ip(v,A,b-r*sg)
                if viol(z,A,b,sg)<=eps: hi=r; best=(V,z,r) if best is None or V>best[0] else best
                else: lo=r
            V1,z1,r=best; VL,zl,y=lp(v,A,b-r*sg); g=y*sg; cap=r*g.sum()-minprice(g)+(VL-V1); Vs,zs,ub=bestsplit(v,A,b,sg); ok=viol(zs,A,b,sg); V0=ip(v,A,b)[0]; R[q,h,seed]=(V1/V0,(Vs-V1)/V1,(ub-V1)/V1,cap/V1,(VL-V1)/V1,ok,r); pickle.dump(R,open(fn,'wb'))
print('done',len(R)); print('rows per item | value spread | one size, % of nominal | best split gain % (found, upper bound) | certificate % | of which integrality | certificate valid | violation of best split')
for q in (1,5,10):
    for h in (0.,1.,2.): a=np.array([x for k,x in R.items() if k[:2]==(q,h)]); print(q,h,'| %.1f | %.2f %.2f | %.2f | %.2f | %s | %.3f'%(100*a[:,0].mean(),100*a[:,1].mean(),100*a[:,2].mean(),100*a[:,3].mean(),100*a[:,4].mean(),bool((a[:,3]>=a[:,1]-1e-3).all()),a[:,5].mean()))
