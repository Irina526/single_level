# portfolio: score stored weights by TRUE conditional simulation, and compute a ceiling: min of -mean'z + g*sd + kappa*P(any limit violated), optimised per context with the true distribution (several starts), and the same plug-in with estimated moments
import sys,pickle,glob,torch,numpy as np
from port import *
torch.set_num_threads(1); Nd=torch.distributions.Normal(0.,1.); ST=torch.tensor(SM.T).double(); bA=torch.tensor(ba); bS=torch.tensor(bs)
def sim(X,ids,M=2000): g=torch.Generator().manual_seed(5); x=torch.as_tensor(X[ids]); m,C=dgp._link_moments(x); e=torch.randn(M,n,dtype=torch.double,generator=g); return torch.clamp(torch.exp(m[:,None]+torch.einsum('cij,mj->cmi',dgp._chol(C),e))-1,-1,3)      # contexts x draws x stocks
def true_stats(z,Us):                                                              # exact conditional measures, pooled over contexts; all cases kept
    z=torch.as_tensor(z).double(); lo=-(z[:,None]*Us); tot=lo.sum(2); bad=((lo>bA+1e-5).any(2))|((lo@ST.T)>bS+1e-5).any(2); v=bad.double().mean(1); t=tot.flatten(); q=torch.quantile(t[::7],.9); return float(v.mean()),float((v>.2).double().mean()),float(q),float(t[t>=q].mean()),float(t.mean())
def direct(b,C,kap,g,Z0,log=None):                                                  # log=(m,C) of the log return for exact single-stock probabilities, else normal
    best=None
    for z0 in Z0:
        th=torch.log(torch.as_tensor(z0).double().clamp_min(1e-4)).requires_grad_(True); op=torch.optim.Adam([th],lr=.05)
        for it in range(300):
            z=torch.softmax(th,1); sd=torch.diagonal(C,dim1=1,dim2=2).sqrt(); zc=z.clamp_min(1e-9)
            if log: a=(1-bA/zc).clamp_min(1e-9); ps=Nd.cdf((torch.log(a)-log[0])/torch.diagonal(log[1],dim1=1,dim2=2).sqrt())*(bA<zc)
            else: ps=Nd.cdf((-bA/zc-b)/sd)
            zs=z[:,None]*ST; vs=torch.einsum('csi,cij,csj->cs',zs,C,zs).clamp_min(1e-14).sqrt(); pj=Nd.cdf((-bS-(zs@b[:,:,None])[:,:,0])/vs); tot=torch.einsum('ci,cij,cj->c',z,C,z).sqrt(); ob=-(b*z).sum(1)+g*tot+kap*(1-torch.prod(1-ps,1)*torch.prod(1-pj,1)); op.zero_grad(); ob.sum().backward(); op.step()
        with torch.no_grad(): best=(ob.clone(),z.clone()) if best is None else (torch.minimum(best[0],ob),torch.where((ob<best[0])[:,None],z,best[1]))
    return best[1].detach().numpy()
