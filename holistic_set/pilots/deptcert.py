# usage: deptcert.py ; Lagrangian certificate (theory.md, Prop. 4) for the departments test: integers, uncertain data multiply the decision, true optimum known (dept_{h}_{seed}.pkl).
# For ANY prices y>=0: best possible value <= max_z { v'z - sum y_l (w_l'z - b_l) - min_{s allowed} sum y_l sd_l(z) s_l }. Prices come from the ONE equal-size solve. Average true joint violation over contexts <= 10%, independent departments.
import sys,pickle,glob,io,contextlib,numpy as np
src=open('dept.py').read().split('res={};')[0]; from scipy.stats import norm
TT=np.geomspace(1e-7,8,4000)                                                     # psi(t)=min_s t*s-log Phi(s), attained where phi/Phi=t
SG=np.linspace(-4,7,22001); LP=-norm.logcdf(SG); HZ=norm.pdf(SG)/norm.cdf(SG); PS=np.interp(TT,HZ[::-1],(HZ*SG+LP)[::-1]); psi=lambda t: np.where(t<TT[0],0.,np.interp(np.minimum(t,TT[-1]),TT,PS))
PAT=sys.argv[1] if len(sys.argv)>1 else 'dept_*_*.pkl'
for f in sorted(glob.glob(PAT)):
    _,h,s=f[:-4].split('_'); sys.argv=['x',h,s]; ns={}; exec(src,ns); r=pickle.load(open(f,'rb')); L,M,n,TE,V,b,wb,sd,grp,Kmax=[ns[k] for k in ('L','M','n','TE','V','b','wb','sd','grp','Kmax')]
    import itertools; SUB=np.array(list(itertools.product((0,1),repeat=M)),float); from scipy.optimize import linprog
    req=r['size']; A=np.vstack([ns['A0']+req*ns['AS'],np.ones(n)]); D=[linprog(-V[i],A_ub=A,b_ub=np.r_[b,Kmax],bounds=(0,1),method='highs') for i in TE]; Y=np.array([-d.ineqlin.marginals for d in D]); lpv=np.mean([-d.fun for d in D]); e=r['equal'][0]
    W=np.array([SUB@wb[grp==l] for l in range(L)]); Q=np.array([np.sqrt(SUB@sd[grp==l]**2) for l in range(L)]); K=SUB.sum(1); best=np.inf; KP=np.geomspace(.003,3,60)
    for fy in (.7,.8,.9,1.,1.1,1.25):
        y,lam=fy*Y[:,:L],Y[:,L]; VV=np.array([[V[i][grp==l]@SUB.T for l in range(L)] for i in TE]); base=VV-lam[:,None,None]*K-y[:,:,None]*(W-b[:,None])            # contexts x departments x subsets
        G=y[:,:,None]*Q; sc=np.mean(Y[:,:L].sum(1)*Q.mean()); kk=KP*sc*5; QX=np.array([(base-k*psi(G/k)).max(2).sum(1) for k in kk])+lam*Kmax                        # for risk price k per unit of -log(1-p)
        tau=np.linspace(0,1.2,25)
        for k in kk:                                                             # price k on the joint violation 1-exp(-r)
            kt=k*np.exp(-tau); Qi=np.array([np.interp(np.log(kt),np.log(kk),QX[:,c]) if 0 else np.interp(kt,kk,QX[:,c]) for c in range(len(TE))]); ub=(Qi-k*(1-np.exp(-tau)*(1+tau))).max(1).mean()+k*.1
            if ub<best: best,arg=ub,(fy,k/sc)
    print('value spread %s world %s | gain of the true optimum over one size %.2f%% | two solves %.2f%%, three %.2f%% | certificate from one solve %.2f%% | of which LP-integer gap %.2f%% | valid %s | price factor %.2f'%(h,s,100*(r['truth'][0]/e-1),100*(r['price2'][0]/e-1),100*(r['price3'][0]/e-1),100*(best/e-1),100*(lpv/e-1),best>=r['truth'][0]-1e-6,arg[0]),flush=True)
