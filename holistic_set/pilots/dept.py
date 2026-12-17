# usage: dept.py h seed ; INTEGER problem, uncertain data multiply the decision, limits mostly separate, and the TRUE optimum is computable.
# 10 departments, 6 candidate projects each (binary). Department l: sum_j w_j z_j <= b_l with normal uncertain weights; at most 24 projects in total. Context changes department values (spread h).
# All box sets: mean'z + s_l * (sum_j sd_j z_j) <= b_l, one MILP per solve. Violation is computed exactly (normal, independent).
#  equal: one size | fixed: own size per department, same in all contexts (average of the price rule) | price2: two solves, risk_l = half equal + half price share, prices from LP duals | price3: one more refinement
#  truth: best decision under the joint chance constraint with one price of risk over contexts; all 64 subsets per department enumerated, then one MILP (this is also Bertsimas-Gupta-Kallus with normal sets, solved to global optimality)
import sys,pickle,time,itertools
import numpy as np
from scipy.optimize import milp,linprog,LinearConstraint,Bounds
from scipy.stats import norm
h,seed=float(sys.argv[1]),int(sys.argv[2]); T0=time.time(); rg=np.random.default_rng(7000+seed); L,M=10,6; n=L*M; NC=40; grp=np.repeat(np.arange(L),M); Kmax=24
wb=rg.uniform(5,15,n); sd=wb*rg.uniform(.1,.4,n); b=.55*np.array([wb[grp==l].sum() for l in range(L)]); B=rg.normal(size=(L,5)); X=rg.normal(size=(2*NC,5))/np.sqrt(5); V=wb*rg.uniform(.8,1.2,n)*np.exp(h*(X@B.T))[:,grp]; TR,TE=range(NC),range(NC,2*NC)
A0=np.zeros((L,n)); A0[grp,np.arange(n)]=wb; AS=np.zeros((L,n)); AS[grp,np.arange(n)]=sd
def pfail(z): m=A0@z; q=np.sqrt((AS**2)@z); return np.where(q>0,norm.sf((b-m)/np.maximum(q,1e-9)),0.)
joint=lambda z: 1-np.prod(1-pfail(z))
def ip(i,s): A=np.vstack([A0+np.asarray(s)[:,None]*AS,np.ones(n)]); r=milp(-V[i],constraints=LinearConstraint(A,-np.inf,np.r_[b,Kmax]),integrality=np.ones(n),bounds=Bounds(0,1),options=dict(mip_rel_gap=1e-3,time_limit=5)); return np.round(r.x)
def duals(i,s): A=np.vstack([A0+np.asarray(s)[:,None]*AS,np.ones(n)]); r=linprog(-V[i],A_ub=A,b_ub=np.r_[b,Kmax],bounds=(0,1),method='highs'); return r.x,-r.ineqlin.marginals[:L]
# a box size s on a department holding k similar projects is about s*sqrt(k) standard deviations: c_l converts
def wts(i,s):                                                                    # value of letting department l fail e times as often
    z,y=duals(i,s); q=np.sqrt((AS**2)@z); t=np.minimum((b-A0@z)/np.maximum(q,1e-9),8.); return y*q*norm.sf(t)/norm.pdf(t),t,(AS@z)/np.maximum(q,1e-9)
def score(Z,I): return np.mean([joint(z) for z in Z]),np.mean([V[i]@z for i,z in zip(I,Z)]),np.mean([joint(z)>.2 for z in Z])
def at(c,t=.1): c=np.array(sorted(c)); return np.interp(t,c[:,0],c[:,1]),np.interp(t,c[:,0],c[:,2])
res={}; GR=(.5,.65,.8,1.,1.25,1.5,1.8); EQ={r:[ip(i,np.full(L,r)) for i in TE] for r in GR}; ceq=[score(EQ[r],TE) for r in GR]; res['equal']=at(ceq); res['equal curve']=[(r,)+tuple(c) for r,c in zip(GR,ceq)]; req=np.interp(.1,[c[0] for c in ceq][::-1],GR[::-1]); res['size']=req
Wt={i:wts(i,np.full(L,req)) for i in list(TR)+list(TE)}; kap=np.mean([Wt[i][0].sum() for i in TR])/.1; peq=norm.sf(np.mean([Wt[i][1] for i in TR]))
def toS(p,i,ref): return np.clip(norm.isf(np.clip(p,1e-5,.45))/np.maximum(ref,1.),.02,4.)                                                         # risk -> size of the box
peqv=.1/L; P2={i:.5*peqv+.5*Wt[i][0]/kap for i in list(TR)+list(TE)}; c_={i:np.where(Wt[i][2]>1,Wt[i][2],np.mean([Wt[k][2] for k in TR])) for i in list(TR)+list(TE)}
S2={i:toS(P2[i],i,c_[i]) for i in P2}; FX=np.mean([np.log(P2[i]) for i in TR],0); cm=np.mean([c_[i] for i in TR],0)
P3={}
for i in TE: w,t,c=wts(i,S2[i]); P3[i]=.5*P2[i]+.5*w/kap
S3={i:toS(P3[i],i,c_[i]) for i in TE}; FR=(.55,.7,.85,1.,1.2,1.45)
for nm,S in (('fixed',{i:toS(np.exp(FX),i,cm) for i in TE}),('price2',S2),('price3',S3)): res[nm]=at([score([ip(i,f*S[i]) for i in TE],TE) for f in FR])
SUB=np.array(list(itertools.product((0,1),repeat=M)),float); OPT=[]
for l in range(L): J=np.where(grp==l)[0]; q=np.sqrt(SUB@sd[J]**2); p=np.where(q>0,norm.sf((b[l]-SUB@wb[J])/np.maximum(q,1e-9)),0.); OPT.append((J,-np.log1p(-np.minimum(p,.999999)),SUB.sum(1)))
def truth(i,k):                                                                 # max value - k * sum -log(1-p_l)
    c=np.concatenate([-(SUB@V[i][J])+k*r for J,r,_ in OPT]); N=len(c); A=np.zeros((L+1,N)); 
    for l in range(L): A[l,l*64:(l+1)*64]=1
    A[L]=np.concatenate([o[2] for o in OPT]); r=milp(c,constraints=LinearConstraint(A,np.r_[np.ones(L),0],np.r_[np.ones(L),Kmax]),integrality=np.ones(N),bounds=Bounds(0,1),options=dict(mip_rel_gap=1e-4,time_limit=5)); x=np.round(r.x); z=np.zeros(n)
    for l in range(L): z[OPT[l][0]]=SUB[x[l*64:(l+1)*64].argmax()]
    return z
res['truth']=at([score([truth(i,f*kap) for i in TE],TE) for f in (.4,.7,1.,1.5,2.4)]); nom=np.mean([V[i]@ip(i,np.zeros(L)) for i in TE]); res['nominal']=nom; pickle.dump(res,open(f'dept_{h}_{seed}.pkl','wb')); e=res['equal'][0]
print('value spread %.1f world %d | equal size %.2f: %.1f%% of nominal, contexts above 20%%: %.2f | gain %%:'%(h,seed,req,100*e/nom,res['equal'][1]),' '.join('%s %.2f (%.2f)'%(k,100*(res[k][0]/e-1),res[k][1]) for k in ('fixed','price2','price3','truth')),'| %.0fs'%(time.time()-T0),flush=True)
