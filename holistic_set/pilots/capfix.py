# certificate for ctxdial.py that matches how the methods are compared: average TRUE joint violation, independent rows. Re-solves the equal-protection LPs only.
import sys,pickle,glob,numpy as np
src=open('ctxdial.py').read().split("def opt(")[0]; out={}
for f in sorted(glob.glob('ctxdial_*_*.pkl')):
    _,q_,s_=f[:-4].split('_'); sys.argv=['x',q_,s_]; ns={}; exec(src,ns); r=pickle.load(open(f,'rb')); norm=ns['norm']; L=ns['L']; rs=r['rs']; TE=ns['TE']; O=[ns['solve'](i,np.full(L,rs)) for i in TE]; G=np.array([o[2]*ns['sg'] for o in O]); S0=np.array([(ns['b']-ns['A']@o[1])/ns['sg'] for o in O]); J=lambda S: 1-np.prod(norm.cdf(S),-1); tgt=J(S0)
    def inner(G,kap):                                                            # min g's + kap*J(s), s in [.3,5], fixed point from two starts
        best=None
        for st in (1.,3.):
            S=np.full(G.shape,st)
            for _ in range(60): P=np.prod(norm.cdf(S),-1,keepdims=True)/norm.cdf(S); Sn=np.clip(np.sqrt(np.maximum(-2*np.log(np.maximum(G,1e-12)/(kap*P)*np.sqrt(2*np.pi)),0)),.3,5); S=.5*S+.5*Sn
            v=(G*S).sum(-1)+kap*J(S); best=(v,S) if best is None else (np.minimum(best[0],v),np.where((v<best[0])[:,None],S,best[1]))
        return best
    KG=np.geomspace(.02,60,60)*G.max(); VV=np.array([inner(G,kp)[0]-kp*0 for kp in KG]); base=(G*S0).sum(-1)                                # Lagrangian bounds: valid for every kappa
    tot=base.mean()-(VV.mean(1)-KG*tgt.mean()).max(); wit=(base-(VV-KG[:,None]*tgt[None]).max(0)).mean(); e=r['equal']; out[int(q_),int(s_)]=[100*(r[k]/e-1) for k in ('const','ctx','price','step','bgk','best')]+[100*wit/e,100*tot/e,100*e/r['V0']]
pickle.dump(out,open('ctxsum.pkl','wb')); print('rows/item seed | fixed, context, learned from prices, price rule, re-optimised, best | certificate within, total | equal % nominal')
for k,v in sorted(out.items()): print(k,np.round(v,2).tolist())
for q in (1,5,10):
    a=np.array([v for k,v in out.items() if k[0]==q]); 
    if len(a): print('mean, %d rows per item, %d worlds:'%(q,len(a)),np.round(a.mean(0),2).tolist())
