# usage: intset.py est seed ; integer portfolio: 5% lots, at most 6 stocks, objective = mean return. Every set is a box cut by one face per limit, solved exactly as a MILP (HiGHS).
# face of stock i: u_i >= mean - s_i sd_i ; face of sector j: w'(u-mean)_S >= -s_j sd(w), w = sector part of the equal-size continuous solution; upper side of the box at 3 sd. Only the distances s differ: equal / from context / from prices.
from cp import *
from scipy.stats import norm
from scipy.optimize import milp,LinearConstraint,Bounds
import time,os
T=time.time(); mode,s=sys.argv[1],int(sys.argv[2]); X,Y,mu,C=data(s); ids=np.r_[VA[:150],TE[:150]]; H,K,UPS=.05,6,3.; NL=n
R=pickle.load(open(f'share_g0_{mode}_{s}.pkl','rb')); idm={i:j for j,i in enumerate(np.r_[VA,TE[:300]])}
if mode=='true': b,CC=mu,C
else:
    A1=np.c_[np.ones(NT),X]; b=A1@np.linalg.lstsq(A1[TR],Y[TR],rcond=None)[0]; E=(Y-b)[TR]; CC=np.zeros_like(C)
    for i,x in enumerate(X): q=np.argsort(((X[TR]-x)**2).sum(1))[:60]; CC[i]=.95*np.cov(E[q].T)+.05*np.cov(E.T)
fn=f'intset_{mode}_{s}.pkl'; out=pickle.load(open(fn,'rb')) if os.path.exists(fn) else {}; Us=sim(X,ids[150:],800); z1={i:R['one'][5][1][idm[i]] for i in ids}                       # equal-size solution at size about 1.77
# variables: k_i (lots), y_i, lam_j, e+_i, e-_i
nv=n+n+k+n+n; I0,Y0,L0,P0,M0=0,n,2*n,2*n+k,3*n+k
def solve_set(i,sz):
    sd=np.sqrt(np.diag(CC[i])); m=b[i]; f=1.
    while True:
        ss,si=sz[:k]*f,sz[k:]*f; cap=np.floor(np.minimum(ba/np.maximum(si*sd-m,1e-6)/H,20)+1e-9); ub=np.r_[cap,np.ones(n),np.full(k,50.),np.full(2*n,50.)]; A=[];lo=[];hi=[]
        a=np.zeros(nv); a[:n]=1; A.append(a); lo.append(20); hi.append(20); a=np.zeros(nv); a[Y0:Y0+n]=1; A.append(a); lo.append(0); hi.append(K)
        for q in range(n): a=np.zeros(nv); a[q]=1; a[Y0+q]=-20; A.append(a); lo.append(-np.inf); hi.append(0)
        for j,S in enumerate(SI):
            w=z1[i][S]+.02; w=w/w.sum(); sw=np.sqrt(w@CC[i][np.ix_(S,S)]@w); a=np.zeros(nv); a[S]=-m[S]*H; a[L0+j]=ss[j]*sw; a[P0+S]=si[S]*sd[S]; a[M0+S]=UPS*sd[S]; A.append(a); lo.append(-np.inf); hi.append(bs[j])
            for c,q in enumerate(S): a=np.zeros(nv); a[q]=H; a[L0+j]=-w[c]; a[P0+q]=-1; a[M0+q]=1; A.append(a); lo.append(0); hi.append(0)
        r=milp(np.r_[-m*H,np.zeros(nv-n)],constraints=LinearConstraint(np.array(A),lo,hi),integrality=np.r_[np.ones(2*n),np.zeros(nv-2*n)],bounds=Bounds(0,ub))
        if r.x is not None: return np.round(r.x[:n])*H,f
        f*=.9
W1=R['W1']; kap_=np.mean([W1[i].sum() for i in TR])/.1; p0=norm.sf(1.8); R['step','sizes']=np.array([norm.isf(np.clip(.5*p0+.5*W1[i]/kap_,1e-5,.45)) for i in np.r_[VA,TE[:300]]],np.float32)      # price rule from ONE equal-size solve, no training
GR=dict(one=np.r_[np.linspace(.8,2.2,8),2.5,2.9],step=(.5,.6,.72,.85,1.,1.15,1.35,1.6,1.9,2.3),ctx=(.5,.62,.75,.87,1.,1.15,1.35,1.6,1.95,2.4,3.),price=(.5,.62,.75,.87,1.,1.15,1.35,1.6,1.95,2.4,3.))
for m in GR:
    for r in GR[m]:
        if (m,r) in out: continue
        if time.time()-T>140: pickle.dump(out,open(fn,'wb')); print('partial',mode,s,len(out)); sys.exit(3)
        t=time.time(); Z=np.array([solve_set(i,np.full(n+k,r) if m=='one' else r*R[m,'sizes'][idm[i]].astype(float))[0] for i in ids]); dt=(time.time()-t)/len(ids); lim=np.array([rows(a,u).max()>1e-5 for a,u in zip(Z,Y[ids])]); out[m,r]=(Z.astype(np.float32),true_stats(Z[150:],Us),lim[:150].mean(),dt)
pickle.dump(out,open(fn,'wb')); print('done int',mode,s,'%.0f'%(time.time()-T),'ms per solve %.1f'%(1e3*np.mean([v[3] for v in out.values()])))
