# 50-item knapsack, true distribution, 24 problems (same as bound.py): what would ONE equal-size solve predict for the gain from unequal protection of the 3 rows? LP duals at the calibrated box size.
import sys
from kp import *
from scipy.optimize import linprog
from scipy.stats import norm
for cf in (1.,.25):
    W=World(1); rg=np.random.default_rng(7); xt=W.x(24); v,c=W.vc(24); c=np.ceil(cf*c); o=[]
    for i in range(24):
        m=W.base(xt[i]); sd=m*.25/np.sqrt(3); S=m[None]*rg.uniform(.75,1.25,(4000,1,50)); lp=lambda r: linprog(-v[i],A_ub=m+r*sd,b_ub=c[i],bounds=(0,1),method='highs'); lo,hi=0.,1.5
        for _ in range(12): r=(lo+hi)/2; z=lp(r).x; bad=((S@z)>c[i]+1e-6).any(1).mean()>.1; lo,hi=(r,hi) if bad else (lo,r)
        q=lp(hi); z,y=q.x,-q.ineqlin.marginals; s_=np.sqrt((sd**2)@(z**2)); t=(c[i]-m@z)/s_; w=y*s_*norm.sf(t)/norm.pdf(t); p=norm.sf(t); nom=-lp(0.).fun; ph=w/w.sum(); kl=w.sum()*np.sum(np.where(ph>1e-12,ph*np.log(np.maximum(ph,1e-12)/(p/p.sum())),0)); o.append((100*(1+q.fun/nom),100*kl/nom,(y>1e-9).sum(),hi,100*(y@s_)*(t[y>1e-9].min() if (y>1e-9).any() else 0)/nom))
    o=np.array(o); print('capacity x%.2f: protection costs %.2f%% of the nominal value | gain predicted from one solve: mean %.2f, max %.2f points | active rows %.1f | box size %.2f'%(cf,o[:,0].mean(),o[:,1].mean(),o[:,1].max(),o[:,2].mean(),o[:,3].mean()))
