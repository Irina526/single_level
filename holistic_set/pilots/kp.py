# Contextual 0-1 knapsack with uncertain weights: own implementation of the published recipe (arXiv 2510.04951 code, genWeights; arXiv 2611.35987 App. A.1).
# deg 6, noise half-width .25 shared by the 3 rows of an item, 10 features, capacities .18/.2/.22. The decision maker sees features x, values v, capacities c.
import numpy as np, time
from scipy.optimize import milp, LinearConstraint, Bounds
P,D=10,3
class World:
    def __init__(s,seed,n=50,deg=6,nw=.25,ratio=(.18,.2,.22)): s.r=np.random.default_rng(seed); s.n,s.deg,s.nw=n,deg,nw; s.B=s.r.binomial(1,.5,(D,n,P)); s.cap=10*np.array(ratio)*s.B.sum((1,2))
    def x(s,N): return s.r.uniform(0,1,(N,P))
    def base(s,x): return 10*(1+(3+np.einsum('lip,...p->...li',s.B,x)/np.sqrt(P))**s.deg)/3.5**s.deg
    def w(s,x): return s.base(x)*s.r.uniform(1-s.nw,1+s.nw,(len(x),1,s.n))
    def draws(s,x,M): return s.base(x)[None]*s.r.uniform(1-s.nw,1+s.nw,(M,1,s.n))      # M conditional draws at one x
    def vc(s,N): return np.clip(s.r.gumbel(100,20,(N,s.n)),5,None),np.ceil(s.cap*s.r.uniform(1-s.nw,1+s.nw,(N,D)))
def solve(v,A,b,ny=0,tl=10,gap=1e-3):
    n=len(v); r=milp(-np.r_[v,np.zeros(ny)],constraints=LinearConstraint(A,-np.inf,b),integrality=np.ones(n+ny),bounds=Bounds(0,1),options=dict(mip_rel_gap=gap,time_limit=tl)); return None if r.x is None else np.round(r.x[:n])
def ell(v,mu,H,r,c,cuts,gap=1e-3):                                              # mu_l'z + r||H_l z|| <= c_l by gradient cuts valid for every r
    k=0
    while True:
        A=np.vstack([mu]+[mu[l]+r*np.array(cuts[l]) for l in range(D) if cuts[l]]); b=np.r_[c,np.concatenate([np.full(len(cuts[l]),c[l]) for l in range(D) if cuts[l]]) if any(cuts) else []]
        z=solve(v,A,b,tl=4,gap=gap); k+=1; ok=True
        if z is None: return np.zeros(len(v)),k
        for l in range(D):
            h=H[l]@z; q=np.linalg.norm(h)
            if mu[l]@z+r*q>c[l]*(1+5e-4): cuts[l].append(H[l].T@h/q); ok=False
        if ok or k>6: return z,k
def saa(v,S,c,k,th,tl=10,gap=1e-3):                                             # S: scenarios x rows x items; at most k scenarios may fail, buffer th on every row
    M,_,n=S.shape; cc=c/(1+th); A=np.zeros((M*D+1,n+M)); b=np.zeros(M*D+1)
    for l in range(D):
        # strengthened big-M: with at most k failures, row l never needs more than the (k+1)-largest fractional-knapsack bound; use the simple activity bound
        A[l*M:(l+1)*M,:n]=S[:,l]; A[l*M:(l+1)*M,n:]=-np.diag(np.maximum(S[:,l].sum(1)-cc[l],0)); b[l*M:(l+1)*M]=cc[l]
    A[-1,n:]=1; b[-1]=k; return solve(v,A,b,M,tl,gap)
def fracknap(obj,wt,cap):                                                       # max obj'z, wt'z<=cap, 0<=z<=1, vectorised over the rows of obj
    o=np.argsort(-obj/np.maximum(wt,1e-9),1); O=np.take_along_axis(obj,o,1); Wt=wt[o]; cw=np.cumsum(Wt,1); fit=np.clip((cap-(cw-Wt))/np.maximum(Wt,1e-9),0,1); return (O*fit).sum(1)
def saa2(v,S,c,k,th,tl=10,gap=1e-3):                                            # standard strengthening (Qiu et al.; Song et al.): big-M of scenario j = (k+1)-th smallest over i of max S_j'z s.t. S_i'z <= c
    M,_,n=S.shape; cc=c/(1+th); A=np.zeros((M*D+1,n+M)); b=np.zeros(M*D+1)
    for l in range(D):
        U=np.stack([fracknap(S[:,l],S[i,l],cc[l]) for i in range(M)],1); big=np.sort(U,1)[:,k]; A[l*M:(l+1)*M,:n]=S[:,l]; A[l*M:(l+1)*M,n:]=-np.diag(np.maximum(big-cc[l],0)); b[l*M:(l+1)*M]=cc[l]
    A[-1,n:]=1; b[-1]=k; n_=len(v); t=time.time(); r=milp(-np.r_[v,np.zeros(M)],constraints=LinearConstraint(A,-np.inf,b),integrality=np.ones(n_+M),bounds=Bounds(0,1),options=dict(mip_rel_gap=gap,time_limit=tl)); return None if r.x is None else np.round(r.x[:n_]),r.status,getattr(r,'mip_gap',np.nan)
def fit(x,w,kind):                                                              # predictor: 'linear' (the benchmark's class) or 'log' (linear model for log weights)
    N=len(x); X1=np.c_[np.ones(N),x]; Y=w.reshape(N,-1); Y=np.log(Y) if kind=='log' else Y; B=np.linalg.lstsq(X1,Y,rcond=None)[0]; E=Y-X1@B; E=E*np.sqrt(N/(N-P-1)); n=w.shape[2]
    def pred(xi):                                                               # returns centre and residual scenarios for context xi
        m=np.r_[1,xi]@B
        if kind=='log': sc=np.exp(m+E); return sc.mean(0).reshape(D,n),sc.reshape(N,D,n)
        return m.reshape(D,n),np.maximum(m+E,0).reshape(N,D,n)
    return pred
