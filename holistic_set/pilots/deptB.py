# usage: deptB.py h seed ; departments test, EVERY context held at no more than 10% true joint violation, no interpolation.
# For each method the best decision along its own path with violation <= 10% is kept (true violation known, same rule for all). truth = exact optimum of the joint chance-constrained integer program (one multiple-choice MILP over all 64 subsets per department).
import sys,pickle,time
src=open('dept.py').read().split('res={};')[0]; exec(src); ids=list(TE)[:1] if h==0 else list(TE)[:24]; GR=np.arange(.2,2.25,.05); C={k:[] for k in ('equal','price2','price3','truth')}
SUB=np.array(list(itertools.product((0,1),repeat=M)),float); OPT=[]
for l in range(L): J=np.where(grp==l)[0]; q=np.sqrt(SUB@sd[J]**2); p=np.where(q>0,norm.sf((b[l]-SUB@wb[J])/np.maximum(q,1e-9)),0.); OPT.append((J,-np.log1p(-np.minimum(p,.999999)),SUB.sum(1)))
def truthB(i):
    c=np.concatenate([-(SUB@V[i][J]) for J,r,_ in OPT]); N=len(c); A=np.zeros((L+2,N))
    for l in range(L): A[l,l*64:(l+1)*64]=1
    A[L]=np.concatenate([o[2] for o in OPT]); A[L+1]=np.concatenate([o[1] for o in OPT]); r=milp(c,constraints=LinearConstraint(A,np.r_[np.ones(L),0,0],np.r_[np.ones(L),Kmax,-np.log(.9)]),integrality=np.ones(N),bounds=Bounds(0,1),options=dict(mip_rel_gap=1e-5,time_limit=8)); x=np.round(r.x); z=np.zeros(n)
    for l in range(L): z[OPT[l][0]]=SUB[x[l*64:(l+1)*64].argmax()]
    return z
def bestpath(i,s,grid):
    v=0.;zb=None
    for f in grid:
        z=ip(i,f*s)
        if joint(z)<=.1+1e-9 and V[i]@z>v: v=V[i]@z; zb=z
    return v
for i in ids:
    C['truth'].append(V[i]@truthB(i)); C['equal'].append(bestpath(i,np.ones(L),GR)); s=np.full(L,1.2)
    for nm in ('price2','price3'):                                                # kappa: the context's own prices share its own 10% budget
        w,t,c=wts(i,s); P=.5*.1/L+.5*.1*w/max(w.sum(),1e-12); cc=np.where(c>1,c,1.7); s=toS_(P,cc) if 0 else np.clip(norm.isf(np.clip(P,1e-5,.45))/np.maximum(cc,1.),.02,4.); C[nm].append(bestpath(i,s,np.arange(.35,2.2,.07)))
a={k:np.array(v) for k,v in C.items()}; pickle.dump(a,open(f'deptB_{h}_{seed}.pkl','wb')); print('value spread %.1f world %d | every context at most 10%% | gain over one size %%: two solves %.2f, three %.2f, true optimum %.2f (largest in one context %.2f) | %.0fs'%(h,seed,*[100*(a[k].sum()/a['equal'].sum()-1) for k in ('price2','price3','truth')],100*(a['truth']/a['equal']-1).max(),time.time()-T0),flush=True)
