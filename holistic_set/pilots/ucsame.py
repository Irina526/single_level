# same 4 days, same 10% average violation for 10 units, 20 units, limit (relaxed problem); bounds: one extra relaxed solve / prices of one solve
import sys,os,pickle,time,numpy as np
D6='.'; sys.path.insert(0,D6); T0=time.time()
from uccore import *
from scipy.stats import norm
from scipy.optimize import brentq
src=open(D6+'/ucana.py').read(); a=src.index('PTS=np.r_'); b=src.index('def at(v,c'); exec(src[a:b])
gs=np.linspace(-4,8,24001); hz=norm.pdf(gs)/norm.cdf(gs)
def inf_gs(g,v):                                             # inf g's over independent-hours set with violation v
    on=g>1e-9*g.max(); tgt=-np.log(1-v); sol=lambda lm: np.interp(g[on]/np.exp(lm),hz[::-1],gs[::-1]); lm=brentq(lambda lm: r_(sol(lm)).sum()-tgt,np.log(g.max())-3,np.log(g.max())+40); return g[on]@sol(lm)
def lpx(m,D,mar):
    lo,hi=m.rhs(D,np.minimum(mar,.985*m.PM.sum()-D)); eq=lo==hi; A=m.A; up=np.isfinite(hi)&~eq; dn=np.isfinite(lo)&~eq; r=linprog(m.c,A_ub=sp.vstack([A[up],-A[dn]]),b_ub=np.r_[hi[up],-lo[dn]],A_eq=A[eq],b_eq=lo[eq],bounds=np.c_[np.zeros(m.N),m.ub],method='highs'); u=r.x[:m.G*24].reshape(m.G,24); return r.fun,m.PM@u-D,-r.ineqlin.marginals[-24:]
TE=[12,13,14,15]
for fl,k,fs in (('uc_1_0.pkl',1,(.85,1.05)),('uc_2_0.pkl',2,(1.05,1.3))):
    R=pickle.load(open(D6+'/'+fl,'rb')); m=UC(k,1); days=R['prep']['days']; row=[]
    for f in fs:
        t=[]
        for d in TE:
            D,sg=days[d]; c,sl,mb=R['equal',f,d]; v=1-np.prod(norm.cdf(sl)); lb,_=lbound(m,D,sg,v); l0,y=m.lprel(D,f*1.8*sg); g=y*sg; t.append((v,c-R['zero',d],c-l0,c-lb,c-l0+f*1.8*g.sum()-inf_gs(g,v),c-mb))
        t=np.mean(t,0); row.append(t); print('%s f %.2f size %.2f | violation %.3f | protection %.0f | in %% of protection: whole-number gap %.0f, bound one extra solve %.0f, prices only %.0f, solver tolerance %.0f'%(fl,f,1.8*f,t[0],t[1],*(100*t[2:]/t[1])),flush=True)
    A,Bb=row; w=(A[0]-.1)/(A[0]-Bb[0]); t=A+w*(Bb-A); print('   -> at 10%%: protection %.0f | whole-number gap %.0f%%, one extra solve %.0f%%, prices only %.0f%%, solver tolerance %.0f%%   [%.0fs]'%(t[1],*(100*t[2:]/t[1]),time.time()-T0),flush=True)
R=pickle.load(open(D6+'/uc_1_0.pkl','rb')); m=UC(1,1); days=R['prep']['days']; c0=[lpx(m,days[d][0],0*days[d][1])[0] for d in TE]; lo,hi=1.8,3.2
def run(r):
    return [(lambda q:(q[0],1-np.prod(norm.cdf(q[1]/days[d][1])),q[1]/days[d][1],q[2]*days[d][1]))(lpx(m,days[d][0],r*days[d][1])) for d in TE]
for _ in range(8):
    r=(lo+hi)/2; v=np.mean([q[1] for q in run(r)]); lo,hi=(lo,r) if v<=.1 else (r,hi)
Q=run(hi); P=np.mean([q[0] for q in Q])-np.mean(c0); one=np.mean([q[3]@q[2]-inf_gs(q[3],q[1]) for q in Q]); ext=np.mean([q[0]-lbound(m,days[d][0],days[d][1],q[1])[0] for q,d in zip(Q,TE)])
print('limit: one common size %.2f | violation %.3f days %s | protection per 10 units %.0f | one extra solve %.0f%%, prices only %.0f%% | [%.0fs]'%(hi,np.mean([q[1] for q in Q]),np.round([q[1] for q in Q],3),P,100*ext/P,100*one/P,time.time()-T0))
