# usage: ctxdial.py q seed ; contexts x change the item values; right-hand-side noise (normal, independent rows), so the certificate is exact theory. 100 training and 100 test contexts.
# equal | const: one trained split | ctx: split learned from context, trained only from LP duals (price-weighted Poisson gradient) | bgk: best split re-optimised per context, same budget each | best: best split with one price of risk (optimum over contexts and rows)
import sys,pickle,time
import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm
from dial_core import L,n,eps,lp
from scipy.optimize import linprog
q,seed=int(sys.argv[1]),int(sys.argv[2]); T0=time.time(); rg=np.random.default_rng(100*q+seed); NTR=NTE=100; H=1.
A=np.zeros((L,n)); grp=np.arange(n)%L
for j in range(n): rows=np.r_[grp[j],rg.permutation(np.delete(np.arange(L),grp[j]))[:q-1]].astype(int); A[rows,j]=rg.uniform(.5,1.5,q)
b=.4*A.sum(1); sg=.15*b*rg.uniform(.6,1.4,L); u=rg.uniform(.7,1.3,n); B=rg.normal(size=(L,5)); X=rg.normal(size=(NTR+NTE,5))/np.sqrt(5); V=u*np.exp(H*(X@B.T))[:,grp]; TR,TE=np.arange(NTR),np.arange(NTR,NTR+NTE)
risk=lambda z: 1-np.prod(norm.cdf((b-A@z)/sg)); GR=np.r_[np.linspace(.4,2.4,21),np.linspace(2.5,4.4,9)]; TS,dT=norm.sf(GR),norm.pdf(GR)
def solve(i,s): return lp(V[i],A,b-np.asarray(s)*sg)
def opt(i,kap=None,bud=None):                                                    # best split: min -v'z + kap*sum t_l, or sum t_l<=bud ; t_l>=Phibar(s_l) by tangents (convex for s>0)
    M=np.zeros((L*len(GR),n+2*L)); h=np.zeros(L*len(GR))
    for l in range(L): r=slice(l*len(GR),(l+1)*len(GR)); M[r,n+l]=-dT; M[r,n+L+l]=-1; h[r]=-TS-dT*GR
    AA=[np.c_[A,np.diag(sg),np.zeros((L,L))],M]; hh=[b,h]
    if bud is not None: AA.append(np.r_[np.zeros(n+L),np.ones(L)][None]); hh.append([bud])
    r=linprog(np.r_[-V[i],np.zeros(L),np.full(L,kap or 0.)],A_ub=np.vstack(AA),b_ub=np.concatenate(hh),bounds=[(0,1)]*n+[(.3,5)]*L+[(0,1)]*L,method='highs'); return r.x[:n],r.x[n:n+L]
def feats(kind,i):
    if kind=='const': return np.eye(L)
    if kind=='price': lv=np.log(np.array([V[i][grp==l].mean() for l in range(L)])*sg/sg.mean()); w1=W1[i]; return np.c_[np.ones(L),np.log(w1+.02*WM)-np.log(WM),lv,(w1>1e-9*WM)]
    lv=np.log(np.array([V[i][grp==l].mean() for l in range(L)])*sg/sg.mean()); F=np.c_[np.ones(L),lv,lv**2,lv-lv.max()]; return F
size=lambda th,F: norm.isf(np.clip(np.exp(F@th),1e-5,.4))
def train(kind,kap,steps=25,bs=40):
    d=feats(kind,0).shape[1]; th=np.zeros(d); th[:]=np.log(eps/L) if kind=='const' else 0; th[0]=np.log(eps/L); m=v=0; av=[]; r2=np.random.default_rng(seed)
    for t in range(1,steps+1):
        g=0
        for i in r2.choice(TR,bs,replace=False): F=feats(kind,i); s=size(th,F); y=solve(i,s)[2]; w=y*sg*norm.sf(s)/norm.pdf(s); g=g+F.T@(kap*norm.sf(s)-w)/bs
        m=.8*m+.2*g; v=.95*v+.05*g*g; th=th-.15*(m/(1-.8**t))/(np.sqrt(v/(1-.95**t))+1e-9); av.append(th.copy())
    return np.mean(av[-8:],0)
def at(curve,t=eps): c=np.array(sorted(curve)); return np.interp(t,c[:,0],c[:,1])
res={}
W1={i:(lambda o: o[2]*sg*norm.sf(2.)/norm.pdf(2.))(solve(i,np.full(L,2.))) for i in np.r_[TR,TE]}; WM=np.mean([W1[i] for i in TR])
eq=[]; keep={}
RG_=(1.3,1.5,1.7,1.9,2.1,2.3,2.55)
for r in RG_: O=[solve(i,np.full(L,r)) for i in TE]; keep[r]=O; eq.append((np.mean([risk(o[1]) for o in O]),np.mean([o[0] for o in O])))
res['equal']=at(eq); rs=np.interp(eps,[e[0] for e in eq][::-1],RG_[::-1]); O=[solve(i,np.full(L,rs)) for i in TE]; Gm=np.array([o[2]*sg for o in O]); S0=np.array([(b-A@o[1])/sg for o in O]); V0=np.mean([lp(V[i],A,b)[0] for i in TE])
def cap(Gm,S0,mode):                                                             # one-pass certificate: largest first-order saving of any split with the same summed risk (both / within context only / between contexts only)
    R0=norm.sf(S0); sg_=lambda k,G: np.clip(np.sqrt(np.maximum(-2*np.log(np.maximum(G,1e-12)/k*np.sqrt(2*np.pi)),0)),.3,5)
    def sol(G,R): f=lambda lk: norm.sf(sg_(np.exp(lk),G)).sum()-R; lk=brentq(f,np.log(G.max())-40,np.log(G.max())+60); return (G*sg_(np.exp(lk),G)).sum()
    if mode=='both': return ((Gm*S0).sum()-sol(Gm.ravel(),R0.sum()))/len(Gm)
    if mode=='within': return np.mean([(Gm[i]*S0[i]).sum()-sol(Gm[i],R0[i].sum()) for i in range(len(Gm))])
res['cap both'],res['cap within']=cap(Gm,S0,'both'),cap(Gm,S0,'within'); kap=np.mean((Gm*norm.sf(S0)/norm.pdf(S0)).sum(1))/eps
bg=[];be=[]
for e in (.06,.085,.11,.14): Z=[opt(i,bud=e)[0] for i in TE]; bg.append((np.mean([risk(z) for z in Z]),np.mean([V[i]@z for i,z in zip(TE,Z)])))
t=time.time()
for kf in (.5,.75,1.1,1.6): Z=[opt(i,kap=kf*kap)[0] for i in TE]; be.append((np.mean([risk(z) for z in Z]),np.mean([V[i]@z for i,z in zip(TE,Z)])))
res['bgk'],res['best']=at(bg),at(be); top=[np.mean([risk(z)>.2 for z in Z])]
for kind in ('const','ctx','price','step'):
    th=train(kind,kap) if kind!='step' else None; c=[]
    for f in (.75,.87,1.,1.15,1.3): O=[solve(i,f*(size(th,feats(kind,i)) if kind!='step' else norm.isf(np.clip(.5*norm.sf(rs)+.5*W1[i]/kap,1e-5,.4)))) for i in TE]; c.append((np.mean([risk(o[1]) for o in O]),np.mean([o[0] for o in O])))
    res[kind]=at(c); res['th',kind]=th; res['raw',kind]=c
res['V0']=V0; res['rs']=rs; pickle.dump(res,open(f'ctxdial_{q}_{seed}.pkl','wb')); e=res['equal']; g=lambda k: 100*(res[k]/e-1)
print('rows per item %d seed %d | equal protection %.1f%% of nominal | gain over equal, %%: const %.2f, learned from context %.2f, learned from prices %.2f, price rule without training %.2f, re-optimised per context %.2f, best possible %.2f | predicted from one pass: within contexts %.2f, total %.2f | %.0fs'%(q,seed,100*e/V0,g('const'),g('ctx'),g('price'),g('step'),g('bgk'),g('best'),100*res['cap within']/e,100*res['cap both']/e,time.time()-T0),flush=True)
