# usage: python kl_contexts.py ; does W*KL(price share||risk share) of Theorem 4 predict the gains measured earlier in the packing test with contexts (../../holistic_set/pilots/ctxdial.py, cert2.txt)?
# Needs only the one-size decisions: 100 small linear programs per world, 12 worlds, prices from the solver's dual, true risks from the slacks. About 10 seconds of CPU.
import os,sys,pickle,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
P=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../holistic_set/pilots')); sys.path.insert(0,P); sys.dont_write_bytecode=True
import numpy as np; t0=time.process_time(); src=open(P+'/ctxdial.py').read().split('def opt(')[0]; meas=pickle.load(open(P+'/data/cert2.pkl','rb')); meas=meas if isinstance(meas,dict) else dict(meas); R=[]
print('limits per item, world | target in every context: formula, measured best | average target: formula (between constraints + between contexts), measured best with floor | in % of the one-size value')
for q in (1,5,10):
    for s in range(4):
        r=pickle.load(open(f'{P}/data/ctxdial_{q}_{s}.pkl','rb')); sys.argv=['x',str(q),str(s)]; ns={}; exec(src,ns); T=ns['norm'].sf; f=ns['norm'].pdf; sg=ns['sg']; w=[]; p=[]
        for i in ns['TE']: o=ns['solve'](i,np.full(ns['L'],r['rs'])); sl=(ns['b']-ns['A']@o[1])/sg; p.append(T(sl)); w.append(o[2]*sg*T(sl)/f(sl))
        w=np.array(w); p=np.array(p); lg=lambda a:np.log(np.maximum(a,1e-300)); Wx,Px=w.sum(1),p.sum(1); wi=(w*(lg(w/Wx[:,None])-lg(p/Px[:,None]))).sum(1).mean(); be=(Wx*(lg(Wx/Wx.mean())-lg(Px/Px.mean()))).mean(); E=abs(r['equal']); m=meas[(str(q),str(s))] if (str(q),str(s)) in meas else meas[(q,s)]
        R.append([q,100*wi/E,m[4],100*be/E,m[5]]); print(f'   {q:2d}, {s} | {100*wi/E:5.2f}  {m[4]:5.2f} | {100*(wi+be)/E:5.2f} ({100*wi/E:.2f} + {100*be/E:.2f})  {m[5]:5.2f}')
R=np.array(R)
for q in (1,5,10): a=R[R[:,0]==q].mean(0); print(f'MEAN {q:2d} limits per item | {a[1]:.2f}  {a[2]:.2f} | {a[1]+a[3]:.2f}  {a[4]:.2f}')
print(f'{time.process_time()-t0:.1f}s of CPU')
