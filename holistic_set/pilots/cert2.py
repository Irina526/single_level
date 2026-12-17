# Corrected certificates (theory.md v2, Sections 1 and 2) for the context test. Re-solves only the equal-size linear programs.
#  within : every context keeps its own joint violation; independent limits; Proposition 1 in each context, averaged (exact set, convex)
#  floor0 : same average summed risk over contexts, every limit keeps s>=0 in every context (convex, one scalar)
import sys,pickle,glob,numpy as np
from scipy.optimize import brentq
src=open('ctxdial.py').read().split("def opt(")[0]; out={}
for f in sorted(glob.glob('ctxdial_*_*.pkl')):
    _,q_,s_=f[:-4].split('_'); sys.argv=['x',q_,s_]; ns={}; exec(src,ns); r=pickle.load(open(f,'rb')); norm=ns['norm']; L=ns['L']; TE=ns['TE']; O=[ns['solve'](i,np.full(L,r['rs'])) for i in TE]; G=np.array([o[2]*ns['sg'] for o in O]); S0=np.array([(ns['b']-ns['A']@o[1])/ns['sg'] for o in O]); E=r['equal']
    H=lambda s: norm.pdf(s)/norm.cdf(s); gs=np.linspace(-4,8,24001); hz=H(gs)                                   # H decreasing
    def within(g,s0):
        on=g>1e-9*g.max(); g=g[on]; R=-norm.logcdf(s0).sum(); sol=lambda lm: np.interp(g/np.exp(lm),hz[::-1],gs[::-1]); fn=lambda lm: -norm.logcdf(sol(lm)).sum()-R; lo,hi=np.log(g.max())-3,np.log(g.max())+40
        return g@s0[on]-g@sol(brentq(fn,lo,hi))                                                                    # larger mu -> smaller ratio -> larger s -> less risk
    w=np.mean([within(G[i],S0[i]) for i in range(len(G))]); R0=norm.sf(S0).sum(); sg_=lambda k: np.clip(np.sqrt(np.maximum(2*(k-np.log(np.maximum(G,1e-300)*np.sqrt(2*np.pi))),0)),0,9); k=brentq(lambda k: norm.sf(sg_(k)).sum()-R0,np.log(G.max())-40,np.log(G.max())+60); t=((G*S0).sum()-(G*sg_(k)).sum())/len(G)
    out[int(q_),int(s_)]=[100*(r[k]/E-1) for k in ('const','ctx','price','step','bgk','best')]+[100*w/E,100*t/E,100*E/r['V0'],r['rs']]
pickle.dump(out,open('cert2.pkl','wb')); print('limits per item, world | gain over one size %: fixed, from context, from prices (trained), price rule (no training), re-optimised per context, best with floor | certificate within, with floor 0 | equal % of nominal, size')
for k,v in sorted(out.items()): print(k,np.round(v,2).tolist())
for q in (1,5,10): a=np.array([v for k,v in out.items() if k[0]==q]); print('MEAN',q,np.round(a.mean(0),2).tolist(),'| within valid for re-optimised:',bool((a[:,6]>=a[:,4]-.05).all()),'| floor valid for best:',bool((a[:,7]>=a[:,5]-.05).all()))
