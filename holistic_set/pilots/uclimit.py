# usage: uclimit.py ; unit commitment, what the bound tends to when there are very many units of each type: the whole-number gap becomes negligible next to the cost of protection, and the relaxed problem (linear programs only) decides.
# One size calibrated so that the relaxed decision breaks a limit with probability 10% on each day (independent hours). Best split of the relaxed problem with the same probability. Also the bound from the prices of the one-size solve alone.
import pickle,glob,time,numpy as np
src=open('ucana.py').read().split("def at(v,c")[0]; exec(src); from scipy.optimize import brentq; T0=time.time()
def lpx(m,D,mar):
    lo,hi=m.rhs(D,np.minimum(mar,.985*m.PM.sum()-D)); eq=lo==hi; A=m.A; up=np.isfinite(hi)&~eq; dn=np.isfinite(lo)&~eq; r=linprog(m.c,A_ub=sp.vstack([A[up],-A[dn]]),b_ub=np.r_[hi[up],-lo[dn]],A_eq=A[eq],b_eq=lo[eq],bounds=np.c_[np.zeros(m.N),m.ub],method='highs'); u=r.x[:m.G*24].reshape(m.G,24); return r.fun,m.PM@u-D,-r.ineqlin.marginals[-24:]
gs=np.linspace(-4,8,24001); hz=norm.pdf(gs)/norm.cdf(gs)
for fl in ('uc_1_0.pkl','uc_1_1.pkl'):
    R=pickle.load(open(fl,'rb')); m=UC(1,1); days=R['prep']['days']; TE=sorted({k[2] for k in R if k!='prep' and k[0]=='best'}); out=[]
    for d in TE:
        D,sg=days[d]; c0=lpx(m,D,0*sg)[0]; lo,hi=1.2,3.2
        for _ in range(8):
            r=(lo+hi)/2; c,sl,y=lpx(m,D,r*sg); v=1-np.prod(norm.cdf(sl/sg)); lo,hi=(lo,r) if v<=.1 else (r,hi)
        c,sl,y=lpx(m,D,hi*sg); v=1-np.prod(norm.cdf(sl/sg)); lb,s=lbound(m,D,sg,v); g=y*sg; on=g>1e-9*g.max(); tgt=-np.log(1-v); sol=lambda lm: np.interp(g[on]/np.exp(lm),hz[::-1],gs[::-1]); lm=brentq(lambda lm: r_(sol(lm)).sum()-tgt,np.log(g.max())-3,np.log(g.max())+40); cap=(g[on]*(sl/sg)[on]).sum()-g[on]@sol(lm)
        out.append((hi,v,100*(c-c0)/c,100*(c-lb)/(c-c0),100*cap/(c-c0),on.sum()))
    o=np.array(out); print('%s | %d days | one size %.2f, violation %.3f | protection costs %.2f%% of total | best split saves %.0f%% of protection (range %.0f-%.0f) | bound from the prices of one solve %.0f%% (range %.0f-%.0f) | hours with a price %.0f | %.0fs'%(fl,len(TE),o[:,0].mean(),o[:,1].mean(),o[:,2].mean(),o[:,3].mean(),o[:,3].min(),o[:,3].max(),o[:,4].mean(),o[:,4].min(),o[:,4].max(),o[:,5].mean(),time.time()-T0),flush=True)
