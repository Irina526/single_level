# usage: ana3.py true|est ; checks comparison B of ana2.py (every context at 10% true violation): how many contexts never reach 10% within the levels that were run, and the comparison on contexts where every method does.
import re,sys
src=open('ana2.py').read().split("for f in sorted(glob.glob(f'share_{mode}_*.pkl')):")[0]; exec(src); OUT={}; ALL=[]; KEEP=[]; PW=[]
for f in sorted(glob.glob(f'share_{mode}_*.pkl')):
    R=pickle.load(open(f,'rb')); s=int(f.split('_')[2][:-4])
    if 'step' not in R: continue
    X,Y,mu,C=data(s); Us=sim(X,TE[:250],1500)
    M={'one':[z for _,z in R['one']][::-1],'fixed':[z for _,z in R['const']][::-1],'context':[z for _,z in R['ctx']][::-1],'prices':[z for _,z in R['price']][::-1],'two solves':[z for _,z in R['step']][::-1],'rebuilt':[z for _,z in R['reshape']][::-1],'BGK one price':[l[1] for l in R['bgk']]}
    ok=np.ones(250,bool); val={}; HI={}
    for m,Z in M.items():
        S=[score(z[200:450],Us) for z in Z]; V=np.array([a[0] for a in S]); G=np.array([a[1] for a in S]); o=np.argsort(V.mean(1)); Vm=np.maximum.accumulate(V[o],0); Gm=G[o]; hi=Vm[0]>.1; lo=Vm[-1]<.1; OUT.setdefault(m,[]).append([hi.mean(),lo.mean()]); ok&=~(hi|lo); HI[m]=hi; val[m]=np.array([np.interp(.1,Vm[:,c],Gm[:,c]) for c in range(250)])
    KEEP.append(ok.mean()); PW.append({m:[(v[k].mean(),val['one'][k].mean(),k.mean()) for k in [~(HI[m]|HI['one'])]][0] for m,v in val.items()}); ALL.append({m:(v.mean(),v[ok].mean()) for m,v in val.items()})
print(mode,len(ALL),'worlds, %.0fs | contexts where every method reaches 10%%: %.0f%%'%(time.time()-T,100*np.mean(KEEP)))
B=np.array([[a['one'][0],a['one'][1]] for a in ALL])
for m in OUT: a=np.array([x[m] for x in ALL]); o=np.mean(OUT[m],0); d=a-B; print('  %-14s already above 10%% at the safest level: %4.1f%% of contexts | still below 10%% at the boldest: %4.1f%% | gain, all contexts %+.1f%% | gain, only contexts where every method reaches 10%% %+.1f%% (%.1f)'%(m,100*o[0],100*o[1],100*d[:,0].mean()/B[:,0].mean(),100*d[:,1].mean()/B[:,1].mean(),100*d[:,1].std(ddof=1)/np.sqrt(len(a))/B[:,1].mean()))

print('pairwise against one size, leaving out contexts where either method is above 10% even at its safest level')
for m in OUT: a=np.array([x[m] for x in PW]); d=a[:,0]-a[:,1]; print('  %-14s gain %+.1f%% (%.1f) on %.0f%% of contexts'%(m,100*d.mean()/a[:,1].mean(),100*d.std(ddof=1)/np.sqrt(len(d))/a[:,1].mean(),100*a[:,2].mean()))
