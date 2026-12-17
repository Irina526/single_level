# usage: python training.py ; five checks for Theorem 6. Exponential tails with hazard 1, W = 1, total risk eps = 10%. A few seconds of CPU.
# A true tail probability of the j-th largest of n errors is (sum of j exponentials) / (sum of n+1 exponentials); losses are cost above the best split.
import os; os.environ['OMP_NUM_THREADS']='1'
import numpy as np, time; from scipy.special import digamma
t0=time.process_time(); rng=np.random.default_rng(0); eps=.1; h=lambda k: np.log(k)-digamma(k); KL=lambda q,p: (q*np.log(q/p)).sum(-1)
def order(n,K,R,L): G=rng.exponential(size=(R,L,K)).cumsum(-1); return G/(G[...,-1:]+rng.gamma(n+1-K,size=(R,L,1)))      # R draws, L limits, K largest errors

print('A. Exact finite-sample loss at equal expected risk: learned split = sum q h(k) - h(n+1), one size = KL + h(K) - h(nL+1), h(k) = log k - digamma(k)')
for q in (np.array([.2,.3,.5]),np.array([.3,.3,.4])):
    L=3; kl=KL(q,np.full(L,1/L)); rule=(L-1)/(2*eps*kl); learned=lambda n:(q*h((n+1)*eps*q)).sum()-h(n+1); one=lambda n:kl+h((n*L+1)*eps/L)-h(n*L+1)
    n=next(m for m in range(20,200000) if learned(m)<one(m)); U=order(999,60,20000,L); k=np.round(1000*eps*q).astype(int); sim=-(q*np.log(U[:,range(L),k-1]/(eps*q))).sum(1)
    print(f'   KL {kl:.4f}: learned split better from n = {n}, rule of the theorem says {rule:.0f} | n = 999: exact {learned(999):.5f}, simulated {sim.mean():.5f} +- {sim.std()/141:.5f}')

print('B. Two limits, prices 1 and 2. Training on cost and counted violations (best of all splits with the allowed count) against the split that is told the price shares; equal true risk')
q=np.array([1,2])/3
for K in (25,100,400,1600):
    n=10*K; R=4000 if K<1000 else 1500; U=order(n,K,R,2); j=np.arange(1,K); cost=-q[0]*np.log(U[:,0,j-1])-q[1]*np.log(U[:,1,K-j-1]); b=cost.argmin(1)+1
    f=lambda a: KL(q,(lambda p:p/p.sum(1,keepdims=True))(np.stack([U[np.arange(R),0,a-1],U[np.arange(R),1,K-a-1]],1))); c=f(b); t=f(np.full(R,round(K*q[0])))
    print(f'   {K:5d} violations: counting loses {c.mean():.5f}, told the shares {t.mean():.5f} (formula {1/(2*K):.5f}), ratio {c.mean()/t.mean():.1f} | counting loss x violations^(2/3) = {c.mean()*K**(2/3):.3f}')

print('C. Six limits, 50 violations in the data. One size, learned split, and the mix s = one size + a (learned - one size), a = max(0, 1 - (L-3)/(n eps D)); equal true risk; times 1000')
L=6; n=500; R=20000; v=np.array([-1,-.6,-.2,.2,.6,1.])
for t in (0,.15,.3,.45,.6,.9,1.2):
    q=np.exp(t*v); q/=q.sum(); k=n*eps*q; U=order(n,40,R,L); lo=np.floor(k).astype(int); w=k-lo; pick=np.where(rng.random((R,L))<w,lo+1,lo); s=-np.log(np.take_along_axis(U,pick[...,None]-1,2)[...,0])
    pool=np.sort(U.reshape(R,-1),1)[:,int(n*eps)-1]; rho=-np.log(pool)[:,None]; x=s-rho; D=(q*(x-(q*x).sum(1,keepdims=True))**2).sum(1); a=np.maximum(0,1-(L-3)/(n*eps*D))[:,None]
    loss=lambda m: KL(q,np.exp(-m)/np.exp(-m).sum(1,keepdims=True)).mean(); kl=KL(q,np.full(L,1/L)); bound=min(L-1,2+2*n*eps*kl)/(2*n*eps)
    print(f'   KL {1e3*kl:6.1f}: one size {1e3*kl:6.1f} | learned {1e3*loss(s):5.1f} (formula {1e3*(L-1)/(2*n*eps):.1f}) | mix {1e3*loss(rho+a*x):5.1f} (limit from theory {1e3*bound:.1f})')
print('D. Same setting. Choose by a count of the violations N_l of the one-size set: G = 2 sum N_l log( (N_l/N) / q_l ). Learned split if G > c (L-1), else one size; times 1000')
for t in (0,.15,.3,.45,.6,.9,1.2):
    q=np.exp(t*v); q/=q.sum(); k=n*eps*q; U=order(n,60,R,L); lo=np.floor(k).astype(int); pick=np.where(rng.random((R,L))<k-lo,lo+1,lo); s=-np.log(np.take_along_axis(U,pick[...,None]-1,2)[...,0])
    pool=np.sort(U.reshape(R,-1),1)[:,int(n*eps)-1]; N=(U<=pool[:,None,None]).sum(2); ph=N/N.sum(1,keepdims=True); G=2*(N*np.log(np.where(N>0,ph,1)/np.where(N>0,q,1))).sum(1); kl=KL(q,np.full(L,1/L)); p=np.exp(-s); l=KL(q,p/p.sum(1,keepdims=True))
    r=lambda c: 1e3*np.where(G>c*(L-1),l,kl).mean()
    print(f'   KL {1e3*kl:6.1f} (A = {1e3*(L-1)/(2*n*eps):.0f}): mean of G/(2N) {1e3*(G/(2*N.sum(1))).mean():6.1f} | one size {1e3*kl:6.1f}, learned {1e3*l.mean():5.1f} | chosen with c=1 {r(1):5.1f}, c=2 {r(2):5.1f} | learned is picked in {100*(G>L-1).mean():3.0f}% and {100*(G>2*(L-1)).mean():3.0f}%')
print('E. As C, but compared at equal expected risk: extra cost times 1000 and (mean total risk / eps). Mix 1 subtracts a(L-3)/(2 n eps), mix 2 subtracts [a(L-3)/2 - 2(1-a)f]/(n eps), f = share of D from limits with learned < one size')
R=60000
for t in (0,.3,.6,1.2):
    q=np.exp(t*v); q/=q.sum(); k=(n+1)*eps*q; U=order(n,40,R,L); lo=np.floor(k).astype(int); pick=np.where(rng.random((R,L))<k-lo,lo+1,lo); s=-np.log(np.take_along_axis(U,np.maximum(pick,1)[...,None]-1,2)[...,0])
    Kp=(n*L+1)*eps/L; pl=np.sort(U.reshape(R,-1),1); kk=np.where(rng.random(R)<Kp-int(Kp),int(Kp)+1,int(Kp)); rho=-np.log(pl[np.arange(R),kk-1])[:,None]; x=s-rho; dev=q*(x-(q*x).sum(1,keepdims=True))**2; D=dev.sum(1); a=np.maximum(0,1-(L-3)/(n*eps*D))[:,None]; f=(dev*(x<0)).sum(1,keepdims=True)/D[:,None]; kl=KL(q,np.full(L,1/L)); ne=n*eps
    def g(m):                                                                       # extra cost, mean risk, and extra cost after a common shift that makes the mean risk equal to eps
        c=1e3*(q*(m+np.log(eps*q))).sum(1).mean(); r=(np.exp(-m)*np.ones(L)).sum(1).mean()/eps; return f'{c:6.1f} ({r:.4f}) -> {c+1e3*np.log(r):5.1f}'
    print(f'   KL {1e3*kl:6.1f}: one size {g(rho)} | learned {g(s)} | plain mix {g(rho+a*x)} | mix 1 {g(rho+a*x-a*(L-3)/(2*ne))} | mix 2 {g(rho+a*x-np.where(a>0,a*(L-3)/2-2*(1-a)*f,0)/ne)} | mix at most {1e3*(min((L-1)/(2*ne),kl+1/ne)+1/(2*ne)):.0f}')
print(f'{time.process_time()-t0:.1f}s of CPU')
