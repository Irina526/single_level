# usage: twosolve.py true|est seed ; adds two "solve twice" arms to share_*.pkl
#  step    : risk of each limit = half the equal share + half its share of the prices from ONE equal-size solve (no training); kappa from the training contexts
#  reshape : face of each limit placed through the slack of the first solution inside a 3-sd box (Hong, Huang, Lam 2021 style)
from cp import *
from scipy.stats import norm
import os,time
T=time.time(); mode,s=sys.argv[1],int(sys.argv[2]); tag=os.environ.get('TAG',''); G0=float(os.environ.get('G0','.5')); fn=f'share{tag}_{mode}_{s}.pkl'; R=pickle.load(open(fn,'rb')); X,Y,mu,C=data(s); ids=np.r_[VA,TE[:300]]
if mode=='true': b,CC=mu,C
else:
    A1=np.c_[np.ones(NT),X]; b=A1@np.linalg.lstsq(A1[TR],Y[TR],rcond=None)[0]; E=(Y-b)[TR]; CC=np.zeros_like(C)
    for i,x in enumerate(X): q=np.argsort(((X[TR]-x)**2).sum(1))[:60]; CC[i]=.95*np.cov(E[q].T)+.05*np.cov(E.T)
Q={i:root(CC[i]) for i in ids}; W1=R['W1']; kap=np.mean([W1[i].sum() for i in TR])/.1; p0=norm.sf(1.8)
def implied(z,i):
    sd=np.sqrt(np.diag(CC[i])); st=(ba/np.maximum(z,1e-9)+b[i])/sd; se=[(bs[j]+b[i][S]@z[S])/max(np.sqrt(z[S]@CC[i][np.ix_(S,S)]@z[S]),1e-9) for j,S in enumerate(SI)]; return np.clip(np.r_[se,st],.15,3.)
z0=R['one'][5][1]; S1={i:norm.isf(np.clip(.5*p0+.5*W1[i]/kap,1e-5,.45)) for i in ids}; S2={i:implied(z0[j].astype(float),i) for j,i in enumerate(ids)}
R['step']=[(r,np.array([robust(b[i],Q[i],G0,r*S1[i][:k],r*S1[i][k:])[0] for i in ids],np.float32)) for r in (.6,.75,.87,1.,1.15,1.35)]
R['reshape']=[(r,np.array([robust(b[i],Q[i],G0,r*S2[i][:k],r*S2[i][k:])[0] for i in ids],np.float32)) for r in (.6,.7,.8,.9,1.,1.15)]
pickle.dump(R,open(fn,'wb')); print('two-solve arms',mode,s,'%.0f'%(time.time()-T))
