# Dial: max v'z, A z + s*sig <= b, 0<=z<=1. Each item uses q of the L rows (q=1 separate ... q=L fully shared); spread h of the value of the rows/items; independent normal row errors.
# One size calibrated so that the decision's TRUE joint violation is eps; the best unequal split is a convex problem, solved to optimality by cuts on sum log Phi(s_l) >= log(1-eps).
import numpy as np, sys, pickle, time
from scipy.optimize import linprog, brentq
from scipy.stats import norm
L,n,eps=10,60,.1
def lp(v,A,rhs):
    r=linprog(-v,A_ub=A,b_ub=rhs,bounds=(0,1),method='highs'); return (None,None,None) if r.status else (-r.fun,r.x,-r.ineqlin.marginals)
def viol(z,A,b,sg): return 1-np.prod(norm.cdf((b-A@z)/sg))
def unequal(v,A,b,sg,s0):
    nv=len(v); c=np.r_[-v,np.zeros(L)]; M=[np.c_[A,np.diag(sg)]]; h=[b]; lo=norm.ppf(1-eps); s=s0.copy()
    for it in range(60):
        d=norm.pdf(s)/norm.cdf(s); M.append(np.r_[np.zeros(nv),-d][None]); h.append([-(np.log(1-eps)-np.log(norm.cdf(s)).sum()+d@s)])
        r=linprog(c,A_ub=np.vstack(M),b_ub=np.concatenate(h),bounds=[(0,1)]*nv+[(lo,6)]*L,method='highs'); s=r.x[nv:]
        if np.log(norm.cdf(s)).sum()>=np.log(1-eps)-1e-5: break
    return -r.fun,s,r.x[:nv]
def minprice(g):                                                              # min g's s.t. prod Phi(s_l) >= 1-eps ; rows with zero price are free
    g=g[g>1e-9*g.max()]; k=len(g)
    if k==1: return g[0]*norm.ppf(1-eps)
    def s(mu):                                                                # g_l = mu*phi/Phi(s): decreasing in s
        t=g/mu; lo,hi=np.full(k,-3.),np.full(k,9.)
        for _ in range(50): m=(lo+hi)/2; big=norm.pdf(m)/norm.cdf(m)>t; lo=np.where(big,m,lo); hi=np.where(big,hi,m)
        return (lo+hi)/2
    f=lambda lm: np.log(norm.cdf(s(np.exp(lm)))).sum()-np.log(1-eps); lm=brentq(f,np.log(g.max())-2,np.log(g.max())+25); return g@s(np.exp(lm))
out=[]; T=time.time()
for q in (1,2,5,10):
    for h in (0.,.5,1.):
        for seed in range(12):
            rg=np.random.default_rng(1000*q+10*seed+int(10*h)); A=np.zeros((L,n)); grp=np.arange(n)%L
            for j in range(n): rows=np.r_[grp[j],rg.permutation(np.delete(np.arange(L),grp[j]))[:q-1]].astype(int); A[rows,j]=rg.uniform(.5,1.5,q)
            rv=np.exp(h*rg.normal(size=L)); v=rg.uniform(.7,1.3,n)*rv[grp]; b=.4*A.sum(1); sg=.15*b*rg.uniform(.7,1.3,L)
            f=lambda r: viol(lp(v,A,b-r*sg)[1],A,b,sg)-eps
            r=brentq(f,.8,2.6,xtol=1e-3); V1,z1,y=lp(v,A,b-r*sg); V0=lp(v,A,b)[0]; sl=(b-A@z1)/sg; g=y*sg
            Vs,ss,zs=unequal(v,A,b,sg,np.full(L,2.3)); bound=r*g.sum()-minprice(g)
            lam=norm.pdf(sl)/norm.sf(sl); w=g/lam; ph=w/w.sum(); pr=norm.sf(sl); pr=pr/pr.sum(); kl=w.sum()*np.where(ph>0,ph*np.log(np.maximum(ph,1e-12)/pr),0).sum()
            out.append((q,h,V1/V0,Vs/V0,(Vs-V1)/V1,bound/V1,kl/V1,(g>1e-9).sum(),viol(zs,A,b,sg)))
pickle.dump(np.array(out),open('dial.pkl','wb')); O=np.array(out); print('%.0fs'%(time.time()-T)); print('rows per item | value spread | one size, % of nominal | best unequal | realized gain % | bound from one solve % | KL formula % | active rows | bound held')
for q in (1,2,5,10):
    for h in (0.,.5,1.):
        a=O[(O[:,0]==q)&(O[:,1]==h)]; print(int(q),h,'| %.1f | %.1f | %.2f | %.2f | %.2f | %.1f | %s'%(100*a[:,2].mean(),100*a[:,3].mean(),100*a[:,4].mean(),100*a[:,5].mean(),100*a[:,6].mean(),a[:,7].mean(),bool((a[:,5]>=a[:,4]-2e-4).all())))
print('correlation of realized gain with bound %.3f, with KL formula %.3f'%(np.corrcoef(O[:,4],O[:,5])[0,1],np.corrcoef(O[:,4],O[:,6])[0,1]))
