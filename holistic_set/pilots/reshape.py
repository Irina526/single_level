# usage: reshape.py true|est seed ; "solve once, rebuild the set from that decision" (Hong, Huang, Lam 2021 style): face of each limit placed through the slack of the first solution, inside a 3-sd box; then one overall factor. Two starting sizes.
from cp import *
from scipy.stats import norm
import os,time
T=time.time(); mode,s=sys.argv[1],int(sys.argv[2]); tag=os.environ.get('TAG',''); G0=float(os.environ.get('G0','.5')); fn=f'share{tag}_{mode}_{s}.pkl'; R=pickle.load(open(fn,'rb')); X,Y,mu,C=data(s); ids=np.r_[VA,TE[:300]]
if mode=='true': b,CC=mu,C
else:
    A1=np.c_[np.ones(NT),X]; b=A1@np.linalg.lstsq(A1[TR],Y[TR],rcond=None)[0]; E=(Y-b)[TR]; CC=np.zeros_like(C)
    for i,x in enumerate(X): q=np.argsort(((X[TR]-x)**2).sum(1))[:60]; CC[i]=.95*np.cov(E[q].T)+.05*np.cov(E.T)
def implied(z,i):                                                                # distance, in standard deviations, at which each limit holds at decision z
    sd=np.sqrt(np.diag(CC[i])); st=(ba/np.maximum(z,1e-9)+b[i])/sd; se=[(bs[j]+b[i][S]@z[S])/max(np.sqrt(z[S]@CC[i][np.ix_(S,S)]@z[S]),1e-9) for j,S in enumerate(SI)]; return np.clip(np.r_[se,st],.15,3.)
z0=R['one'][5][1]; Sz=[implied(z0[j].astype(float),i) for j,i in enumerate(ids)]; Q=[root(CC[i]) for i in ids]; out=[]
for r in (.6,.7,.8,.9,1.,1.15,1.3): out.append((r,np.array([robust(b[i],Q[j],G0,r*Sz[j][:k],r*Sz[j][k:])[0] for j,i in enumerate(ids)],np.float32)))
R['reshape']=out; pickle.dump(R,open(fn,'wb')); print('reshape',mode,s,'%.0f'%(time.time()-T),'median size of the limits that were tight %.2f, others %.2f'%(np.median([a[a<2.]for a in [np.concatenate(Sz)]][0]),np.median(np.concatenate(Sz)[np.concatenate(Sz)>=2.])))
