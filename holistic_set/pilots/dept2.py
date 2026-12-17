# usage: dept2.py h seed ; adds the ONE-SET arms to the departments test (integers, uncertain data multiply the decision).
# One set for all limits: box of half-width R0 standard deviations, cut by one face per department. Face direction = exposure of department l at the first (equal-box) solution z0, distance s_l in standard deviations.
#  cutEq: equal distances | cutPr: distances from the price rule (half equal share, half price share) | support function by LP duality, so the problem stays a mixed-integer linear program
import sys,pickle,time
src=open('dept.py').read().split('res={};')[0]; exec(src); fn=f'dept_{h}_{seed}.pkl'; res=pickle.load(open(fn,'rb')); req=res['size']; import os; R0=float(os.environ.get('R0','2.5')); TG=os.environ.get('R0','')
Wt={i:wts(i,np.full(L,req)) for i in list(TR)+list(TE)}; kap=np.mean([Wt[i][0].sum() for i in TR])/.1; P2={i:.5*.1/L+.5*Wt[i][0]/kap for i in TE}; Z0={i:ip(i,np.full(L,req)) for i in TE}
# variables: z (n binary), y_l (L), e+_j, e-_j (n each)
nv=n+L+2*n
def cut(i,s,rho):
    A=[];lo=[];hi=[]; z0=Z0[i]
    for l in range(L):
        J=np.where(grp==l)[0]; w=sd[J]*z0[J]; q=np.linalg.norm(w); w=w/q if q>0 else w; a=np.zeros(nv); a[J]=wb[J]; a[n+l]=rho*s[l]; a[n+L+J]=rho*R0; a[2*n+L+J]=rho*R0; A.append(a); lo.append(-np.inf); hi.append(b[l])
        for c,j in enumerate(J): a=np.zeros(nv); a[j]=sd[j]; a[n+l]=-w[c]; a[n+L+j]=-1; a[2*n+L+j]=1; A.append(a); lo.append(0); hi.append(0)
    a=np.zeros(nv); a[:n]=1; A.append(a); lo.append(0); hi.append(Kmax); r=milp(np.r_[-V[i],np.zeros(nv-n)],constraints=LinearConstraint(np.array(A),lo,hi),integrality=np.r_[np.ones(n),np.zeros(nv-n)],bounds=Bounds(0,np.r_[np.ones(n),np.full(nv-n,np.inf)]),options=dict(mip_rel_gap=1e-3,time_limit=4)); return np.round(r.x[:n])
eqs=norm.isf(.1/L); same={}
for nm,S in (('cutEq',{i:np.full(L,eqs) for i in TE}),('cutPr',{i:norm.isf(np.clip(P2[i],1e-5,.45)) for i in TE})):
    c=[]
    for f in (.45,.6,.75,.9,1.1):
        Z=[cut(i,S[i],f) for i in TE]; c.append(score(Z,TE)); same[nm,f]=np.mean([(z==Z0[i]).mean() for i,z in zip(TE,Z)])
    res[nm+TG]=at(c); res['raw',nm+TG]=c
pickle.dump(res,open(fn,'wb')); e=res['equal'][0]; print('value spread %.1f world %d | gain over one box size %%:'%(h,seed),' '.join('%s %.2f (%.2f)'%(k,100*(res[k][0]/e-1),res[k][1]) for k in ('fixed','price2','price3','cutEq'+TG,'cutPr'+TG,'truth')),'| share of choices kept from the first solution %.2f'%same['cutPr',.75],'| violation range %.3f-%.3f'%(min(x[0] for x in res['raw','cutPr'+TG]),max(x[0] for x in res['raw','cutPr'+TG])),'| %.0fs'%(time.time()-T0),flush=True)
