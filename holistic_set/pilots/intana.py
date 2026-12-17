# usage: intana.py est ; whole-number portfolio (5% lots, at most 6 stocks, objective = mean return). Decisions from intset.py (one set per method, solved exactly) and, as "direct", the chance model of ../dive5/intp.py (one price of risk for all contexts, local search).
#  A: average true violation 10% | B: every context at no more than 10%: best decision along each method's own levels, contexts where either method has none are left out | C: calibrated on 150 validation cases, from the safest level
from cp import *
import os,time
mode=sys.argv[1]; T=time.time(); A,B_,C_={}, {}, {}; n_=0
def score(z,Us): z=torch.as_tensor(np.asarray(z,float)); lo=-(z[:,None]*Us); bad=((lo>bA+1e-5).any(2))|((lo@ST.T)>bS+1e-5).any(2); return bad.double().mean(1).numpy(),-lo.sum(2).mean(1).numpy()
def at(v,m,t=.1): o=np.argsort(v); return np.interp(t,v[o],m[o])
for f in sorted(glob.glob(f'intset_{mode}_*.pkl')):
    s=int(f.split('_')[2][:-4]); D=pickle.load(open(f,'rb')); X,Y,mu,C=data(s); te=TE[:150]; Us=sim(X,te,1500); M={}
    if sum(m=='price' for m,_ in D)<8: continue
    for m in ('one','step','ctx','price'): M[m]=[(D[m,r][0].astype(float),D[m,r][2]) for r in sorted(r for q,r in D if q==m)]
    g=f'../dive5/intp_{mode}_{s}.pkl'
    if os.path.exists(g): P=pickle.load(open(g,'rb')); M['direct']=[(v[0][:,3:].astype(float),float((np.array([rows(a,u).max()>1e-5 for a,u in zip(v[0][:150,3:].astype(float),Y[VA[:150]])])).mean())) for (m,p),v in P.items() if m=='direct' and p[0]==0.]
    R={}; n_+=1
    for m,L in M.items():
        S=[score(z[150:],Us) for z,_ in L]; V=np.array([a[0] for a in S]); G=np.array([a[1] for a in S]); va=V.mean(1); hi=(V>.2).mean(1); cal=np.array([c for _,c in L]); o=np.argsort(va); bad=np.where(cal[o]>.1)[0]; j=o[0] if len(bad) and bad[0]==0 else o[(bad[0] if len(bad) else len(o))-1]
        A.setdefault(m,[]).append([at(va,G.mean(1)),at(va,hi),va.min(),va.max()]); R[m]=np.where(V<=.1+1e-9,G,-np.inf).max(0); C_.setdefault(m,[]).append([va[j],G[j].mean(),hi[j]])
    for m in R: ok=np.isfinite(R[m])&np.isfinite(R['one']); B_.setdefault(m,[]).append([R[m][ok].mean(),R['one'][ok].mean(),ok.mean()])
se=lambda d: d.std(ddof=1)/np.sqrt(len(d)) if len(d)>1 else float('nan'); print('whole-number portfolio,',mode,n_,'worlds, %.0fs'%(time.time()-T)); b=np.array(A['one'])[:,0]; c=np.array(C_['one'])[:,1]
for m in A:
    a=np.array(A[m]); x=np.array(B_[m]); y=np.array(C_[m]); k=len(a); d=a[:,0]-b[-k:]; e=x[:,0]-x[:,1]; h=y[:,1]-c[-k:]
    print('  %-7s A: return %.4f, gain %+.1f%% (%.1f), contexts above 20%%: %.0f%%, violation range %.3f-%.3f | B: gain %+.1f%% (%.1f) on %.0f%% of contexts | C: true violation %.3f, return %.4f, gain %+.1f%% (%.1f)'%(m,a[:,0].mean(),100*d.mean()/b.mean(),100*se(d)/b.mean(),100*a[:,1].mean(),a[:,2].mean(),a[:,3].mean(),100*e.mean()/x[:,1].mean(),100*se(e)/x[:,1].mean(),100*x[:,2].mean(),y[:,0].mean(),y[:,1].mean(),100*h.mean()/c.mean(),100*se(h)/c.mean()))
