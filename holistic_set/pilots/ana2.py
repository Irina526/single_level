# usage: ana2.py true|est ; share_{mode}_*.pkl scored by exact simulation on 250 test contexts. Same objective (-mean + .5 sd) for every method; only the protection of the 13 limits differs.
#  A: average true violation 10% | B: EVERY context at 10% true violation | C: after calibration on 200 validation cases (scan from the safest level, stop at the first level whose violation exceeds 10%) | D: no calibration
import sys,glob,pickle,time
from cp import *
mode=sys.argv[1]; T=time.time(); rowsA,rowsB,rowsC,rowsD={}, {}, {}, {}
def score(z,Us):                                                                   # per-context violation and mean return, pooled CVaR90 of loss
    z=torch.as_tensor(np.asarray(z,float)); lo=-(z[:,None]*Us); tot=lo.sum(2); bad=((lo>bA+1e-5).any(2))|((lo@ST.T)>bS+1e-5).any(2); t=tot.flatten(); q=torch.quantile(t[::7],.9); return bad.double().mean(1).numpy(),-tot.mean(1).numpy(),float(t[t>=q].mean())
def budget(L,e):
    P=np.stack([l[2].sum(1) for l in L]); Z=np.stack([l[1] for l in L]).astype(float); P=np.maximum.accumulate(P,0); out=[]
    for c in range(P.shape[1]):
        j=np.searchsorted(P[:,c],e)
        if j==0: out.append(Z[0,c]); continue
        if j==len(L): out.append(Z[-1,c]); continue
        a=(e-P[j-1,c])/max(P[j,c]-P[j-1,c],1e-9); out.append((1-a)*Z[j-1,c]+a*Z[j,c])
    return np.array(out)
def at(v,m,t=.1): o=np.argsort(v); return np.interp(t,v[o],m[o])
for f in sorted(glob.glob(f'share_{mode}_*.pkl')):
    R=pickle.load(open(f,'rb')); s=int(f.split('_')[2][:-4])
    if 'step' not in R: continue
    X,Y,mu,C=data(s); Us=sim(X,TE[:250],1500); YV=Y[VA]
    M={'one size for all limits':([z for _,z in R['one']][::-1],None),'own size per limit, fixed':([z for _,z in R['const']][::-1],None),'own size, learned from context':([z for _,z in R['ctx']][::-1],None),'own size, learned from prices':([z for _,z in R['price']][::-1],None),'two solves, price rule':([z for _,z in R['step']][::-1],2),'two solves, set rebuilt at z0':([z for _,z in R['reshape']][::-1],1),'BGK, 10% budget per context':([budget(R['bgk'],e) for e in (.02,.035,.05,.07,.1,.14,.2,.3)],4),'BGK, one price of risk':([l[1] for l in R['bgk']],None)}
    for m,(Z,j0) in M.items():
        S=[score(z[200:450],Us) for z in Z]; V=np.array([a[0] for a in S]); G=np.array([a[1] for a in S]); va,ga,cv,hi=V.mean(1),G.mean(1),np.array([a[2] for a in S]),(V>.2).mean(1); cal=np.array([np.mean([rows(a,u).max()>1e-5 for a,u in zip(z[:200],YV)]) for z in Z])
        rowsA.setdefault(m,[]).append([at(va,va),at(va,ga),at(va,cv),at(va,hi)]); Vm=np.maximum.accumulate(V[np.argsort(va)],0); Gm=G[np.argsort(va)]; rowsB.setdefault(m,[]).append(np.mean([np.interp(.1,Vm[:,c],Gm[:,c]) for c in range(V.shape[1])]))
        o=np.arange(len(Z)); bad=np.where(cal[o]>.1)[0]; j=o[(bad[0] if len(bad) else len(o))-1] if not (len(bad) and bad[0]==0) else o[0]; rowsC.setdefault(m,[]).append([va[j],ga[j],cv[j],hi[j]])
        if j0 is not None: rowsD.setdefault(m,[]).append([va[j0],ga[j0],cv[j0],hi[j0]])
n_=len(rowsA['one size for all limits']); print(mode,n_,'seeds, %.0fs'%(time.time()-T)); se=lambda d: d.std(ddof=1)/np.sqrt(len(d))
print('A. average true violation 10%%: mean return | gain over one size (standard error) | CVaR90 of loss | share of contexts above 20%%'); B=np.array(rowsA['one size for all limits'])[:,1]
for m,a in rowsA.items(): a=np.array(a); d=a[:,1]-B; print('  %-32s %.4f | %+.1f%% (%.1f) | %.4f | %.0f%%'%(m,a[:,1].mean(),100*d.mean()/B.mean(),100*se(d)/B.mean(),a[:,2].mean(),100*a[:,3].mean()))
print('B. EVERY context at 10% true violation: mean return | gain over one size'); B=np.array(rowsB['one size for all limits'])
for m,a in rowsB.items(): a=np.array(a); d=a-B; print('  %-32s %.4f | %+.1f%% (%.1f)'%(m,a.mean(),100*d.mean()/B.mean(),100*se(d)/B.mean()))
print('C. calibrated on 200 validation cases: true violation | mean return | gain | CVaR90 | share above 20%'); B=np.array(rowsC['one size for all limits'])[:,1]
for m,a in rowsC.items(): a=np.array(a); d=a[:,1]-B; print('  %-32s %.3f | %.4f | %+.1f%% (%.1f) | %.4f | %.0f%%'%(m,a[:,0].mean(),a[:,1].mean(),100*d.mean()/B.mean(),100*se(d)/B.mean(),a[:,2].mean(),100*a[:,3].mean()))
print('D. no calibration: true violation | mean return | CVaR90 | share above 20%')
for m,a in rowsD.items(): a=np.array(a); print('  %-32s %.3f | %.4f | %.4f | %.0f%%'%(m,a[:,0].mean(),a[:,1].mean(),a[:,2].mean(),100*a[:,3].mean()))
pickle.dump((rowsA,rowsB,rowsC,rowsD),open(f'ana2_{mode}.pkl','wb'))
