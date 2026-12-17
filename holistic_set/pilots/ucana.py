# usage: ucana.py ; unit commitment results. Cost at 10% joint violation over the 24 hours: (A) average over test days, (B) every day at 10%. Errors independent across hours, or strongly autocorrelated (AR(1), .8).
# saving is given in % of total cost and in % of what protection costs (one size minus no margin). Certificate: every day keeps its own violation; best split of the relaxed problem (one linear program per day).
import glob,pickle,sys,numpy as np
from uccore import *
from scipy.stats import norm
rg=np.random.default_rng(3); X=rg.normal(size=(20000,24)); 
for t in range(1,24): X[:,t]=.8*X[:,t-1]+.6*X[:,t]
PTS=np.r_[np.linspace(.0,2.6,27),np.linspace(2.8,4.4,9)]; r_=lambda s: -norm.logcdf(s); dr=lambda s: -norm.pdf(s)/norm.cdf(s)
def lbound(m,D,sg,eps):                                                          # min relaxed cost over all protection vectors with joint (independent) violation eps
    T=24; n=m.N; lo,hi=m.rhs(D,np.zeros(T)); eq=lo==hi; up=np.isfinite(hi)&~eq; dn=np.isfinite(lo)&~eq; E=sp.csr_matrix((-sg,(np.arange(m.m1,m.m1+T),np.arange(T))),(m.A.shape[0],T)); A1=sp.hstack([m.A,E,sp.csr_matrix((m.A.shape[0],T))]).tocsr(); K=len(PTS); rr=np.repeat(np.arange(T),K); q=np.tile(PTS,T)
    tan=sp.csr_matrix((np.r_[dr(q),-np.ones(T*K)],(np.r_[np.arange(T*K),np.arange(T*K)],np.r_[n+rr,n+T+rr])),(T*K,n+2*T)); bud=sp.csr_matrix((np.ones(T),(np.zeros(T,int),np.arange(n+T,n+2*T))),(1,n+2*T)); r=linprog(np.r_[m.c,np.zeros(2*T)],A_ub=sp.vstack([A1[up],-A1[dn],tan,bud]),b_ub=np.r_[hi[up],-lo[dn],dr(q)*q-r_(q),-np.log(1-eps)],A_eq=A1[eq],b_eq=lo[eq],bounds=np.r_[np.c_[np.zeros(n),m.ub],np.tile([-1,4.4],(T,1)),np.tile([0,np.inf],(T,1))],method='highs'); return r.fun,r.x[n:n+T]
def at(v,c,t=.1): o=np.argsort(v); return np.interp(t,v[o],c[o])
NM=dict(equal='one size',fixed='own size per hour, same every day',price='two solves, price rule',relax='split from the relaxed problem',best='best possible split')
for fl in sorted(glob.glob('uc_*_*.pkl')):
    R=pickle.load(open(fl,'rb')); cp_=int(fl.split('_')[1]); m=UC(cp_,1); days=R['prep']['days']; TE=sorted({k[2] for k in R if k!='prep' and k[0]=='best'}); TE=[d for d in TE if sum(k!='prep' and k[-1]==d for k in R)>=29]
    if not TE: continue
    zero=np.mean([R['zero',d] for d in TE]); print(fl,'| %d units, %d days | cost without margin %.0f'%(m.G,len(TE),zero))
    for nm,viol in (('independent hours',lambda s: 1-np.prod(norm.cdf(s))),('correlated hours',lambda s: (X>s).any(1).mean())):
        res={}; 
        for k in NM:
            F=sorted({q[1] for q in R if q!='prep' and q[0]==k}); V=np.array([[viol(R[k,f,d][1]) for d in TE] for f in F]); C=np.array([[R[k,f,d][0] for d in TE] for f in F]); oA=np.argsort(V.mean(1)); Vm=np.maximum.accumulate(V[oA],0); res[k]=(at(V.mean(1),C.mean(1)),np.mean([np.interp(.1,Vm[:,j],C[oA][:,j]) for j in range(len(TE))]),V.mean(1).min(),V.mean(1).max(),np.interp(.1,V.mean(1)[oA],(V>.2).mean(1)[oA]))
        e=res['equal']; pa,pb=e[0]-zero,e[1]-zero; print('  %s: protection with one size costs %.2f%% of total'%(nm,100*pa/e[0]))
        for k in NM: a=res[k]; print('    %-36s saving (A) %.3f%% of cost = %.0f%% of protection | (B) %.0f%% of protection | days above 20%%: %.0f%% | violation range %.3f-%.3f'%(NM[k],100*(1-a[0]/e[0]),100*(e[0]-a[0])/pa,100*(e[1]-a[1])/pb,100*a[4],a[2],a[3]))
    F=sorted({q[1] for q in R if q!='prep' and q[0]=='equal'}); V=np.array([[1-np.prod(norm.cdf(R['equal',f,d][1])) for d in TE] for f in F]); j=np.abs(V.mean(1)-.1).argmin(); f=F[j]; tot=[];gap=[];one=[]
    for jj,d in enumerate(TE):
        D,sg=days[d]; c=R['equal',f,d][0]; lb,_=lbound(m,D,sg,max(V[j,jj],1e-4)); l0,y=m.lprel(D,f*1.8*sg); g=y*sg; on=g>1e-9*g.max(); H=lambda s: norm.pdf(s)/norm.cdf(s); gs=np.linspace(-4,8,24001); hz=H(gs)
        from scipy.optimize import brentq
        sol=lambda lm: np.interp(g[on]/np.exp(lm),hz[::-1],gs[::-1]); tgt=-np.log(1-max(V[j,jj],1e-4)); lm=brentq(lambda lm: r_(sol(lm)).sum()-tgt,np.log(g.max())-3,np.log(g.max())+40); one.append(c-l0+f*1.8*g.sum()-g[on]@sol(lm)); tot.append(c-lb); gap.append(c-l0)
    pr=np.mean([R['equal',f,d][0]-R['zero',d] for d in TE]); print('  certificate, independent hours, every day keeps its own violation (average %.3f): no split saves more than %.0f%% of protection (one extra relaxed solve) or %.0f%% (prices of one solve only); whole-number gap alone %.0f%%; hours with a price %d of 24'%(V[j].mean(),100*np.mean(tot)/pr,100*np.mean(one)/pr,100*np.mean(gap)/pr,on.sum()))
