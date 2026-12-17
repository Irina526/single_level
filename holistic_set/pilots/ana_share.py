# share_*.pkl -> at TRUE mean violation of 10% (250 test contexts, exact simulation): mean return, CVaR, share of contexts above 20%; then after calibration on 200 validation cases (one outcome each)
import sys,glob,pickle
from cp import *
mode=sys.argv[1]; t0=.1; TAB={}; CAL={}; FIX={}
def curve(Zs,Us,YV): return np.array([np.r_[true_stats(z[200:450],Us),np.mean([rows(a,u).max()>1e-5 for a,u in zip(z[:200],YV)])] for z in Zs])
def budget(L,e):                                                                 # per-context budget: move along the ladder until the summed risk reaches e
    P=np.stack([l[2].sum(1) for l in L]); Z=np.stack([l[1] for l in L]).astype(float); P=np.maximum.accumulate(P,0); out=[]
    for c in range(P.shape[1]):
        j=np.searchsorted(P[:,c],e)
        if j==0: out.append(Z[0,c]); continue
        if j==len(L): out.append(Z[-1,c]); continue
        a=(e-P[j-1,c])/max(P[j,c]-P[j-1,c],1e-9); out.append((1-a)*Z[j-1,c]+a*Z[j,c])
    return np.array(out)
for f in sorted(glob.glob(f'share_{mode}_*.pkl')):
    R=pickle.load(open(f,'rb')); s=int(f.split('_')[2][:-4])
    if 'price' not in R: continue
    X,Y,mu,C=data(s); ids=np.r_[VA,TE[:300]]; Us=sim(X,TE[:250],1500); YV=Y[VA]
    M={'one size':[z for _,z in R['one']],'BGK, budget per context':[budget(R['bgk'],e) for e in (.02,.035,.05,.07,.1,.14,.2,.3)],'BGK, same price':[l[1] for l in R['bgk']],'set: own size per limit':[z for _,z in R['const']][::-1],'set: sizes from context':[z for _,z in R['ctx']][::-1],'set: sizes from prices':[z for _,z in R['price']][::-1]}
    for m,Z in M.items():
        a=curve(Z,Us,YV); o=np.argsort(a[:,0]); b_=a[o]; TAB.setdefault(m,[]).append([np.interp(t0,b_[:,0],b_[:,c]) for c in (0,4,3,1)]); ok=np.where(a[:,5]<=.1)[0]; j=ok[np.argmin(a[ok,4])] if len(ok) else a[:,5].argmin(); CAL.setdefault(m,[]).append(a[j,[0,4,3,1]])
        if m.startswith('BGK, b'): FIX.setdefault('BGK at face value (10%)',[]).append(a[4,[0,4,3,1]])
        if m.startswith('set'): FIX.setdefault(m+' at face value',[]).append(a[::-1][4,[0,4,3,1]] if False else a[len(Z)-1-4,[0,4,3,1]])
print(mode,len(TAB['one size']),'seeds | violation, mean return, CVaR90 of loss, share of contexts above 20%'); B=np.array(TAB['one size'])
print('AT EQUAL TRUE VIOLATION 10%')
for m,a in TAB.items(): a=np.array(a); d=-(a-B)[:,1]; print('  %-26s'%m,'%.3f  %.4f  %.4f  %.2f'%(a[:,0].mean(),-a[:,1].mean(),a[:,2].mean(),a[:,3].mean()),'| return gain %+.4f (se %.4f) = %+.0f%%'%(d.mean(),d.std(ddof=1)/np.sqrt(len(d)) if len(d)>1 else 0,100*d.mean()/-B[:,1].mean()))
print('AFTER CALIBRATION ON 200 VALIDATION CASES')
for m,a in CAL.items(): a=np.array(a); print('  %-26s'%m,'%.3f  %.4f  %.4f  %.2f'%(a[:,0].mean(),-a[:,1].mean(),a[:,2].mean(),a[:,3].mean()))
print('WITHOUT CALIBRATION')
for m,a in FIX.items(): a=np.array(a); print('  %-40s'%m,'%.3f  %.4f  %.4f  %.2f'%(a[:,0].mean(),-a[:,1].mean(),a[:,2].mean(),a[:,3].mean()))
