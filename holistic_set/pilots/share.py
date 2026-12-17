# usage: share.py true|est seed ; 10-stock portfolio, same objective for every method: min -mean'z + .5*sd. Only the protection of the 13 limits differs.
#  one   : one size for all limits and contexts
#  bgk   : per-limit levels eps_l optimised for every context with a union bound (Bertsimas-Gupta-Kallus eq. 9, normal model), price ladder; the per-context budget is applied afterwards
#  const : own size per limit, the same in all contexts, trained
#  ctx   : own size per limit from context features, trained (no extra solve at deployment)
#  price : own size per limit from the prices of ONE equal-size solve plus features, trained
# training: p_l(x)=exp(theta'phi), size = normal quantile of p; exact gradient sum_l (kappa p_l - w_l) phi_l, w_l = dual * margin derivative / hazard. No differentiation through the solver.
from cp import *
from scipy.stats import norm
import time,os
T=time.time(); mode,s=sys.argv[1],int(sys.argv[2]); X,Y,mu,C=data(s); ids=np.r_[VA,TE[:300]]; G0,KAP=float(os.environ.get('G0','.5')),.15
if mode=='true': b,CC=mu,C
else:
    A1=np.c_[np.ones(NT),X]; b=A1@np.linalg.lstsq(A1[TR],Y[TR],rcond=None)[0]; E=(Y-b)[TR]; CC=np.zeros_like(C)
    for i,x in enumerate(X): q=np.argsort(((X[TR]-x)**2).sum(1))[:60]; CC[i]=.95*np.cov(E[q].T)+.05*np.cov(E.T)
Q=[root(c) for c in CC]; SD=np.sqrt(np.einsum('cii->ci',CC)); fn=f"share{os.environ.get('TAG','')}_{mode}_{s}.pkl"; R=pickle.load(open(fn,'rb')) if os.path.exists(fn) else {}; Us=sim(X,TE[:250],1500)
def save(): pickle.dump(R,open(fn,'wb'))
def stop(): 
    if time.time()-T>150: save(); print('partial',mode,s,list(R)); sys.exit(3)
def one(i,sz):                                                                   # returns z, w (value of multiplying each limit's risk by e), shrink factor
    o=robust(b[i],Q[i],G0,sz[:k],sz[k:]); z,y,f=o[0],o[2],o[3]; dm=np.r_[[np.linalg.norm(Q[i][:,S]@z[S]) for S in SI],SD[i]*z]; sf=np.maximum(sz*f,.05); return z,np.maximum(y,0)*dm*norm.sf(sf)/norm.pdf(sf),f
def water(i,r=1.8):                                                              # marginal return when stocks are filled to their caps in order of mean
    cap=ba/np.maximum(r*SD[i]-b[i],1e-3); o=np.argsort(-b[i]); c=np.cumsum(cap[o]); j=min(np.searchsorted(c,1.),n-1); return b[i][o[j]]
def feats(kind,i):
    if kind=='const': return np.eye(n+k)
    m=b[i]/SD[i]; nu=water(i); cf=np.log(ba*SD[i]/np.maximum(1.8*SD[i]-b[i],.02)**2); ad=(b[i]-nu)/SD[i]; F=np.zeros((n+k,11))
    F[k:,0]=1; F[k:,1]=m; F[k:,2]=cf; F[k:,3]=np.maximum(ad,0); F[k:,4]=np.minimum(ad,0); F[:k,6]=1; F[:k,7]=[m[S].mean() for S in SI]; F[:k,8]=[max(b[i][S].max()-nu,0)*5 for S in SI]; F[:k,9]=np.log(bs/.1)
    if kind=='price': w1=W1[i]; F[k:,5]=np.log(w1[k:]+.001)+5; F[:k,10]=np.log(w1[:k]+.001)+5
    return F
def sizes(th,F): return np.clip(norm.isf(np.clip(np.exp(F@th),1e-5,.45)),.15,3.6)
def train(kind,steps=36,B=60):
    rg=np.random.default_rng(s); Ph={i:feats(kind,i) for i in TR}; d=Ph[0].shape[1]; th=np.zeros(d); th[:]=np.log(.03) if kind=='const' else 0
    if kind!='const': th[0]=th[6]=np.log(.03)
    m=v=0; hist=[]; av=[]
    for t in range(1,steps+1):
        g=np.zeros(d); ob=0
        for i in rg.choice(TR,B,replace=False):
            F=Ph[i]; p=np.exp(np.clip(F@th,np.log(1e-5),np.log(.45))); z,w,f=one(i,sizes(th,F)); g+=F.T@(KAP*p-w); ob+=-(b[i]@z)+G0*np.linalg.norm(Q[i]@z)+KAP*p.sum()
        g/=B; m=.8*m+.2*g; v=.95*v+.05*g*g; th=th-.12*(m/(1-.8**t))/(np.sqrt(v/(1-.95**t))+1e-6); hist.append(ob/B); av.append(th.copy())
    return np.mean(av[-10:],0),hist
def evaluate(fs): Z=np.array([fs(i) for i in ids]); return Z
if 'bgk' not in R:
    bt,Ct=torch.tensor(b[ids]),torch.tensor(CC[ids]); sd=torch.diagonal(Ct,dim1=1,dim2=2).sqrt(); z0=np.array([one(i,np.full(n+k,1.8))[0] for i in ids]); L=[]
    for kap in (2.,1.2,.8,.55,.4,.3,.22,.16,.12,.09,.065,.045):
        th=torch.log(torch.as_tensor(np.maximum(z0,2e-3)).double()).requires_grad_(True); op=torch.optim.Adam([th],lr=.07)
        for it in range(130):
            z=torch.softmax(th,1); ps=Nd.cdf((-bA/z.clamp_min(1e-9)-bt)/sd); zs=z[:,None]*ST; vs=torch.einsum('csi,cij,csj->cs',zs,Ct,zs).clamp_min(1e-14).sqrt(); pj=Nd.cdf((-bS-(zs@bt[:,:,None])[:,:,0])/vs); tot=torch.einsum('ci,cij,cj->c',z,Ct,z).sqrt(); P=torch.cat([pj,ps],1)
            ob=-(bt*z).sum(1)+G0*tot+kap*P.sum(1); op.zero_grad(); ob.sum().backward(); op.step()
        z0=z.detach().numpy(); L.append((kap,z0.astype(np.float32),P.detach().numpy().astype(np.float32)))
    R['bgk']=L; save(); stop()
if 'one' not in R: R['one']=[(r,evaluate(lambda i: one(i,np.full(n+k,r))[0]).astype(np.float32)) for r in np.linspace(.7,2.2,8)]; save(); stop()
if 'W1' not in R: R['W1']={i:one(i,np.full(n+k,1.8))[1] for i in np.r_[TR,ids]}; save(); stop()
W1=R['W1']
for kind in ('const','ctx','price'):
    if ('th',kind) not in R: R['th',kind]=train(kind); save(); stop()
    if kind not in R:
        th=R['th',kind][0]; SZ={i:sizes(th,feats(kind,i)) for i in ids}; R[kind,'sizes']=np.array([SZ[i] for i in ids],np.float32); R[kind]=[(r,evaluate(lambda i: one(i,r*SZ[i])[0]).astype(np.float32)) for r in (.5,.62,.75,.87,1.,1.15,1.35,1.6)]; save(); stop()
print('done',mode,s,'%.0f'%(time.time()-T))
