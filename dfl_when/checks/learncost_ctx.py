# usage: python learncost_ctx.py ; checks the extension of Theorem 6 to rules that depend on context: expected loss = W * (extra parameters) / (2 * expected number of violations).
# Protection of limit l in context x is theta'phi(x,l), fitted by quantile regression in which limit l in context x gets risk proportional to its price. Exponential errors, fixed prices, the best rule lies in the class, W = 1.
# A common shift then restores the true total risk 10%. Loss is computed on 4000 fresh contexts. About one minute of CPU.
import os; os.environ['OMP_NUM_THREADS']='1'; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, time; from scipy.optimize import linprog; from scipy import sparse as sp
t0=time.process_time(); rng=np.random.default_rng(0); L,eps=3,.1
def phi(n,dx):                                                                 # common level, L-1 limit effects, dx context effects that differ by sign across limits
    x=rng.normal(size=(n,dx)); F=np.zeros((n,L,L+dx)); F[:,:,0]=1
    for l in range(1,L): F[:,l,l]=1
    F[:,:,L:]=x[:,None,:]*np.array([1.,-.5,.3])[None,:,None]; return F.reshape(n*L,-1)
print('context features | extra parameters | n | violations expected | loss found +- s.e. | formula')
for dx in (1,4):
    th=np.r_[0,.4,-.3,np.full(dx,.25)]; FT=phi(4000,dx); th[0]=np.log(np.exp(-FT@th).reshape(-1,L).sum(1).mean()/eps); sT=FT@th; wT=np.exp(-sT)/eps
    for n,R in ((500,60),(1500,30)):
        out=[]
        for _ in range(R):
            F=phi(n,dx); p=np.exp(-F@th); xi=rng.exponential(size=n*L); m,d=F.shape
            r=linprog(np.r_[np.zeros(d),1-p,p],A_eq=sp.hstack([sp.csr_matrix(F),sp.eye(m),-sp.eye(m)]),b_eq=xi,bounds=[(None,None)]*d+[(0,None)]*(2*m),method='highs'); s=FT@r.x[:d]; s+=np.log(np.exp(-s).reshape(-1,L).sum(1).mean()/eps); out.append((wT*(s-sT)).reshape(-1,L).sum(1).mean())
        print(f'   {dx} | {d-1} | {n} | {n*eps:.0f} | {np.mean(out):.4f} +- {np.std(out)/R**.5:.4f} | {(d-1)/(2*n*eps):.4f}',flush=True)
print(f'{time.process_time()-t0:.1f}s of CPU')
