# Same problems as dial.py. Best unequal split by ONE LP with a fine piecewise-linear model of -log Phi(s_l) (then refined), and the outer approximation in margin space: cuts V(s)>=V_k+g_k'(s-s_k) from K ordinary solves.
import numpy as np, sys, pickle, time
from scipy.optimize import linprog, brentq
from scipy.stats import norm
from dial_core import *
sel=[int(a) for a in sys.argv[1].split(',')]; hs=[float(a) for a in sys.argv[2].split(',')]; NS=int(sys.argv[3]); out=[]; T=time.time(); GR=np.r_[np.linspace(1.28,2.4,15),np.linspace(2.5,4.5,9)]
def pwl(c,A,b,sg,pts,sfix=None):                                               # min c'z + ..., variables z,s,t ; t_l >= tangent of -log Phi at pts ; sum t <= -log(1-eps)
    nv=len(c); M=[np.c_[A,np.diag(sg),np.zeros((L,L))]]; h=[b]
    for l in range(L):
        s=np.array(pts[l]); d=norm.pdf(s)/norm.cdf(s); R=np.zeros((len(s),nv+2*L)); R[:,nv+l]=-d; R[:,nv+L+l]=-1; M.append(R); h.append(np.log(norm.cdf(s))-d*s)
    M.append(np.r_[np.zeros(nv+L),np.ones(L)][None]); h.append([-np.log(1-eps)]); r=linprog(np.r_[c,np.zeros(2*L)],A_ub=np.vstack(M),b_ub=np.concatenate(h),bounds=[(0,1)]*nv+[(norm.ppf(1-eps),6)]*L+[(0,None)]*L,method='highs'); return r.fun,r.x[:nv],r.x[nv:nv+L]
def best(v,A,b,sg):
    pts=[list(GR) for _ in range(L)]
    for _ in range(3): f,z,s=pwl(-v,A,b,sg,pts); [pts[l].append(s[l]) for l in range(L)]
    k=brentq(lambda t: np.log(norm.cdf(s+t)).sum()-np.log(1-eps),-.5,.5); return -f,lp(v,A,b-(s+k)*sg)[0],s                     # upper bound on the best split, and the value of a feasible split
def master(cuts):                                                              # min t s.t. t>=V_k+g_k'(s-s_k), joint risk <= eps
    pts=[list(GR) for _ in range(L)]; pts=[p+[c[2][l] for c in cuts] for l,p in enumerate(pts)]; M=[];h=[]
    for V,g,s0 in cuts: M.append(np.r_[g,np.zeros(L),-1.][None]); h.append([g@s0-V])
    for l in range(L): s=np.array(pts[l]); d=norm.pdf(s)/norm.cdf(s); R=np.zeros((len(s),2*L+1)); R[:,l]=-d; R[:,L+l]=-1; M.append(R); h.append(np.log(norm.cdf(s))-d*s)
    M.append(np.r_[np.zeros(L),np.ones(L),0.][None]); h.append([-np.log(1-eps)]); r=linprog(np.r_[np.zeros(2*L),1.],A_ub=np.vstack(M),b_ub=np.concatenate(h),bounds=[(norm.ppf(1-eps),4.5)]*L+[(0,None)]*L+[(None,None)],method='highs'); return r.fun,r.x[:L]
K=6
for q in sel:
    for h in hs:
        for seed in range(NS):
            v,A,b,sg=inst(q,h,seed); f=lambda r: viol(lp(v,A,b-r*sg)[1],A,b,sg)-eps; r=brentq(f,.8,2.6,xtol=1e-4); V1,z1,y=lp(v,A,b-r*sg); V0=lp(v,A,b)[0]; UB,VF,ss=best(v,A,b,sg); cuts=[(-V1,y*sg,np.full(L,r))]; lo=[];hi=[V1]
            for k in range(K):
                t,s=master(cuts); lo.append(-t); s=.5*(s+(ss*0+np.average([c[2] for c in cuts],axis=0))) if k else s; kk=brentq(lambda t_: np.log(norm.cdf(s+t_)).sum()-np.log(1-eps),-3,3); s=s+kk; Vk,_,y=lp(v,A,b-s*sg); cuts.append((-Vk,y*sg,s)); hi.append(max(hi[-1],Vk))
            out.append(np.r_[q,h,V1/V0,(VF-V1)/V1,(UB-V1)/V1,(np.array(lo)-V1)/V1,(np.array(hi)-V1)/V1]); pickle.dump(np.array(out),open(f'dial2_{sys.argv[1]}.pkl','wb'))
O=np.array(out); print('%.0fs'%(time.time()-T)); print('rows per item | value spread | one size %% of nominal | best unequal gain %% (feasible, upper) | certificate after 1..%d solves | best split found after 1..%d solves'%(K,K+1))
for q in sel:
    for h in hs: a=100*O[(O[:,0]==q)&(O[:,1]==h)]; print(int(q),h,'| %.1f | %.2f %.2f |'%(a[:,2].mean(),a[:,3].mean(),a[:,4].mean()),np.round(a[:,5:5+K].mean(0),2).tolist(),'|',np.round(a[:,5+K:].mean(0),2).tolist(),'| certificate valid:',bool((a[:,5]>=a[:,3]-.02).all()))
