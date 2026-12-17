# usage: python prices_move.py ; why does W*KL overstate the gain when all limits share decisions? Adds the response of the prices to the formula.
# For 40 contexts per world: prices g and their response M are measured by moving one protection at a time by +-h (20 small linear programs), then the best split of the model g's + s'Ms/2 under the same total risk is computed.
# Compared with the measured gain of re-optimizing the split in every context (average over those same contexts, solved here by tangent cuts). About 20 seconds of CPU.
import os,sys,pickle,time; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
P=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../holistic_set/pilots')); sys.path.insert(0,P); sys.dont_write_bytecode=True
import numpy as np; from scipy.optimize import minimize
t0=time.process_time(); src=open(P+'/ctxdial.py').read().split('def feats(')[0]; h=.3
print('limits per item, world | gain in % of the one-size value, target in every context: formula with fixed prices | with moving prices | true best split')
for q,s in ((1,0),(5,0),(10,0),(10,1)):
    r=pickle.load(open(f'{P}/data/ctxdial_{q}_{s}.pkl','rb')); sys.argv=['x',str(q),str(s)]; ns={}; exec(src,ns); T=ns['norm'].sf; f=ns['norm'].pdf; sg,L=ns['sg'],ns['L']; a=[]
    for i in ns['TE'][:40]:
        o=ns['solve'](i,np.full(L,r['rs'])); sl=np.minimum((ns['b']-ns['A']@o[1])/sg,4.); p=T(sl); V0=ns['V'][i]@o[1]; w=o[2]*sg*p/f(sl); W=w.sum(); kl=(w*(np.log(np.maximum(w,1e-300)/W)-np.log(p/p.sum()))).sum()
        val=lambda s_:(lambda u:(ns['V'][i]@u[1],u[2]*sg))(ns['solve'](i,s_)); g=np.zeros(L); M=np.zeros((L,L))
        for l in range(L): e=np.zeros(L); e[l]=h; up,dn=val(sl+e),val(sl-e); g[l]=(dn[0]-up[0])/(2*h); M[:,l]=(up[1]-dn[1])/(2*h)
        M=(M+M.T)/2; ev,U=np.linalg.eigh(M); M=(U*np.maximum(ev,0))@U.T; G=lambda d:g@d+d@M@d/2
        m=minimize(G,np.zeros(L),jac=lambda d:g+M@d,bounds=[(max(.3,x-2.5)-x,2.) for x in sl],constraints={'type':'ineq','fun':lambda d:(p.sum()-T(sl+d).sum())/p.sum(),'jac':lambda d:f(sl+d)/p.sum()},method='SLSQP',options=dict(maxiter=200,ftol=1e-10))
        z,_=ns['opt'](i,bud=p.sum()); a.append([kl,-m.fun,ns['V'][i]@z-V0,V0])
    a=np.array(a).mean(0); print(f'   {q:2d}, {s} | {100*a[0]/a[3]:5.2f} | {100*a[1]/a[3]:5.2f} | {100*a[2]/a[3]:5.2f}',flush=True)
print(f'{time.process_time()-t0:.1f}s of CPU')
