# The paper's portfolio example (n=10, N=1000), same generator, seeds, splits and budgets; solved directly with ECOS. Copies of the paper's data module only; nothing is written to the paper's repository.
import numpy as np, torch, ecos, time
from scipy import sparse as sp, linalg as sl
import data_sector as DS
n,k,NT=10,3,1000; KW=dict(snr=2.,vol_level=.15,extra_mean_scale=.6,steepness=8.,interaction_scale=1.,factor_share=.75,vol_amp=.8,momentum_scale=.25,u_clip_lo=-1.,u_clip_hi=3.)
dgp=DS.SectorReturnDGP(n,k,np.random.RandomState(27).uniform(DS.MU_NOM_LO,DS.MU_NOM_HI,n),**KW)
def ladder(m,spread,gm,seed): l=np.geomspace(1/np.sqrt(spread),np.sqrt(spread),m); l=l*(gm/np.exp(np.log(l).mean())); return l[np.random.RandomState(seed).permutation(m)]
ba=ladder(n,3.,.04,4321); bs=ladder(k,2.,.10,4322); SM=DS.sector_matrix(n,k); SI=[np.where(SM[:,j]>0)[0] for j in range(k)]
def data(seed):                                                                  # seed = 10..19 as in the paper; finseed = 10*seed
    f=10*seed; X,Y=DS.generate_pretrain_dataset(dgp,NT,f,context_seed=1000+f); m,c=dgp.moments(torch.as_tensor(X)); return X,Y,m.numpy(),c.numpy()
TR,VA,TE=np.arange(300),np.arange(300,500),np.arange(500,1000)
root=lambda C: np.linalg.cholesky(C+1e-12*np.eye(len(C))).T
def solve(b,Q,r0,rs,ri,cmax=None,w0=1.):                                           # min L; rows: -b'z + r0|Qz|<=L ; sector j: -b_S'z_S + rs_j|Q_S z_S|<=bs_j ; stock i: z_i*(ri_i*sd_i-b_i)<=ba_i. returns z,L,duals
    sd=np.linalg.norm(Q,axis=0); den=ri*sd-b; G=[];h=[]; nv=n+1
    G.append(np.c_[-np.eye(n),np.zeros(n)]); h.append(np.zeros(n)); G.append(np.c_[np.diag(np.maximum(den,0)),np.zeros(n)]); h.append(ba)           # linear rows first
    for (idx,r,b0,t) in [(np.arange(n),r0,0.,1.)]+[(SI[j],rs[j],bs[j],0.) for j in range(k)]:
        M=np.zeros((n+1,nv)); q=np.zeros(n+1); M[0,idx]=-b[idx]; M[0,n]=-t; q[0]=b0; QQ=np.zeros((n,n)); QQ[:,idx]=Q[:,idx]; M[1:,:n]=-r*QQ; G.append(M); h.append(q)
    G=sp.csc_matrix(np.vstack(G)); h=np.concatenate(h); A=sp.csc_matrix(np.r_[np.ones(n),0.][None]); s=ecos.solve(np.r_[np.zeros(n),1.],G,h,dict(l=2*n,q=[n+1]*(k+1)),A,np.ones(1),verbose=False,abstol=1e-7,reltol=1e-7,feastol=1e-7)
    if s['info']['exitFlag'] not in (0,10): return None
    y=s['z']; return s['x'][:n],s['x'][n],np.r_[[y[2*n+(k+1-k)*0+q*(n+1)] for q in range(1,k+1)],y[n:2*n]]                                             # duals: sectors then stocks (multiplier of the row's level)
def robust(b,Q,r0,rs,ri):                                                          # shrink the limit sizes by 10% until the caps can sum to one
    f=1.
    for t in range(40):
        o=solve(b,Q,r0,rs*f,ri*f)
        if o is not None: return o+(f,)
        f*=.9
    return np.full(n,1/n),0.,np.zeros(n+k),0.
def rows(z,u): return np.r_[[-u[S]@z[S]-bs[j] for j,S in enumerate(SI)],-u*z-ba]
def stats(Z,L,U):                                                                  # the paper's measures: violation (with the certificate row), infeasible share, then VaR90/CVaR90/average of -u'z on feasible instances
    ob=-(Z*U).sum(1); lim=np.array([rows(z,u).max() for z,u in zip(Z,U)]); inf=lim>1e-5; v=np.maximum(lim,ob-L)>1e-5; o=ob[~inf]; q=np.quantile(o,.9); return v.mean(),inf.mean(),q,o[o>=q].mean(),o.mean()
