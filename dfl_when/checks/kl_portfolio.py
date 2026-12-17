# usage: python kl_portfolio.py FOLDER ; FOLDER holds share_est_*.pkl (25 MB, not copied; ../../holistic_set/pilots/share.py makes them). Does the formula explain the portfolio gains? Here the data multiply the decisions, so Theorem 8(c) applies, locally.
# Gains in the objective are given in % of the mean return of one size, because the objective itself is close to zero.
# Everything is measured inside the estimated normal model: objective = mean - sd/2, risk of a limit = normal tail of its slack, total risk = sum over the 13 limits. One size is taken where the average total risk is 10%.
# "best" = the per-context optimized splits saved as 'bgk' (12 prices of risk, gradient solver, so slightly below the true best). average target: one price of risk for all contexts. target in every context: each context keeps the total risk it has under one size.
import os,sys,pickle,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
P=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../holistic_set/pilots')); sys.path.insert(0,P); sys.dont_write_bytecode=True; F=sys.argv[1]
from port import *; from scipy.special import ndtr
t0=time.process_time(); pdf=lambda s:np.exp(-s*s/2)/np.sqrt(2*np.pi); NC=150; out=[]
print('world | size | target in every context: formula, best | average target: formula (between constraints + between contexts), best | in % of the mean return of one size')
for s in (10,11,12,13):
    X,Y,mu,C=data(s); ids=np.r_[VA,TE[:300]][200:200+NC]; A1=np.c_[np.ones(NT),X]; b=A1@np.linalg.lstsq(A1[TR],Y[TR],rcond=None)[0]; E=(Y-b)[TR]; R=pickle.load(open(f'{F}/share_est_{s}.pkl','rb')); Q={}; SD={}
    for i in ids: q=np.argsort(((X[TR]-X[i])**2).sum(1))[:60]; c=.95*np.cov(E[q].T)+.05*np.cov(E.T); Q[i]=root(c); SD[i]=np.sqrt(np.diag(c))
    def ev(i,z):                                                                # objective, protection of the 13 limits at decision z, their spreads
        z=np.maximum(z,1e-9); dm=np.r_[[np.linalg.norm(Q[i][:,S]@z[S]) for S in SI],SD[i]*z]; sl=np.r_[[(bs[j]+b[i][S]@z[S]) for j,S in enumerate(SI)],ba+b[i]*z]/dm; return b[i]@z-.5*np.linalg.norm(Q[i]@z),sl,dm
    path=[(r,np.mean([ndtr(-ev(i,Z[200+c])[1]).sum() for c,i in enumerate(ids)])) for r,Z in R['one']]; rs=np.interp(.1,[p for _,p in path][::-1],[r for r,_ in path][::-1])
    w=[];p=[];o1=[];mr=[]
    for i in ids: o=robust(b[i],Q[i],.5,np.full(k,rs),np.full(n,rs)); v,sl,dm=ev(i,o[0]); pp=ndtr(-sl); w.append(np.maximum(o[2],0)*dm*pp/np.maximum(pdf(sl),1e-300)); p.append(np.maximum(pp,1e-12)); o1.append(v); mr.append(b[i]@o[0])
    w=np.array(w); p=np.array(p); o1=np.array(o1); lg=lambda a:np.log(np.maximum(a,1e-300)); Wx,Px=w.sum(1),p.sum(1); wi=(w*(lg(w/Wx[:,None])-lg(p/Px[:,None]))).sum(1).mean(); be=(Wx*(lg(Wx/Wx.mean())-lg(Px/Px.mean()))).mean()
    ob=np.array([[ev(i,Z[200+c])[0] for c,i in enumerate(ids)] for _,Z,_ in R['bgk']]); rk=np.array([[ndtr(-ev(i,Z[200+c])[1]).sum() for c,i in enumerate(ids)] for _,Z,_ in R['bgk']])
    av=np.interp(Px.mean(),rk.mean(1),ob.mean(1)); pc=np.mean([np.interp(Px[c],np.maximum.accumulate(rk[:,c]),ob[:,c]) for c in range(NC)]); E0=np.mean(mr); out.append([100*wi/E0,100*(pc-o1.mean())/E0,100*(wi+be)/E0,100*be/E0,100*(av-o1.mean())/E0])
    a=out[-1]; print(f'   {s} | {rs:.2f} | {a[0]:5.1f}  {a[1]:5.1f} | {a[2]:5.1f} ({a[0]:.1f} + {a[3]:.1f})  {a[4]:5.1f}',flush=True)
a=np.mean(out,0); print(f'   MEAN      | {a[0]:5.1f}  {a[1]:5.1f} | {a[2]:5.1f} ({a[0]:.1f} + {a[3]:.1f})  {a[4]:5.1f}'); out=np.array(out); print(f'   formula / best, by world: every context {np.round(out[:,0]/out[:,1],2)}, average target {np.round(out[:,2]/out[:,4],2)}'); print(f'{time.process_time()-t0:.1f}s of CPU')
