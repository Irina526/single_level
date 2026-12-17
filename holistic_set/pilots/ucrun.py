# usage: ucrun.py copies seed ; unit commitment, 24 hourly capacity limits jointly, uncertain demand. Test days = contexts. Spreads differ by hour and by day, do not depend on the decision.
# margins s_t*sg_t. equal: one size | fixed: own size per hour, same every day | price: risk = half equal + half price share, prices from ONE relaxed solve at the equal size | relax: best split of the RELAXED problem (one linear program), then one whole-number solve with that split
# best: whole-number problem with the split as extra variables, one price of risk over days, every hour keeps at least s=.5 ; stores cost and standardised slack of every decision, so violation can be computed for any error model
import sys,pickle,os,time
from uccore import *
from scipy.stats import norm
cp_,seed=int(sys.argv[1]),int(sys.argv[2]); T0=time.time(); fn=f'uc_{cp_}_{seed}.pkl'; R=pickle.load(open(fn,'rb')) if os.path.exists(fn) else {}; m=UC(cp_,1); rg=np.random.default_rng(50+seed); ND=24; h=np.arange(24); GAP=5e-4
days=[]
for d in range(ND):
    sh=1+.05*np.sin(2*np.pi*(h-rg.uniform(0,24))/24)+.03*np.sin(4*np.pi*(h-rg.uniform(0,12))/12); D=np.minimum(D0*cp_*rg.uniform(.82,.98)*sh,1400*cp_); pk,wd=rg.uniform(7,20),rg.uniform(2,4); nu=.015+.05*rg.uniform(.5,1.2)*np.exp(-.5*((h-pk)/wd)**2)+.01*rg.uniform(0,1,24); days.append((D,nu*D))
TR,TE=range(12),range(12,12+int(os.environ.get('UCDAYS','9'))); r_=lambda s: -norm.logcdf(s); dr=lambda s: -norm.pdf(s)/norm.cdf(s); PTS=np.r_[np.linspace(.5,2.6,15),np.linspace(2.8,4.4,5)]; RHO=1.8
def wt(d,rho=RHO): D,sg=days[d]; y=m.lprel(D,rho*sg)[1]; return y*sg*norm.sf(rho)/norm.pdf(rho)
def relax(d,kap):                                                                # relaxed best split at price kap (linear program with tangents)
    D,sg=days[d]; T=24; n=m.N; lo,hi=m.rhs(D,np.zeros(T)); eq=lo==hi; up=np.isfinite(hi)&~eq; dn=np.isfinite(lo)&~eq; E=sp.csr_matrix((-sg,(np.arange(m.m1,m.m1+T),np.arange(T))),(m.A.shape[0],T)); A1=sp.hstack([m.A,E,sp.csr_matrix((m.A.shape[0],T))]).tocsr(); K=len(PTS); rr=np.repeat(np.arange(T),K); q=np.tile(PTS,T)
    tan=sp.csr_matrix((np.r_[dr(q),-np.ones(T*K)],(np.r_[np.arange(T*K)]*1 if 0 else np.r_[np.arange(T*K),np.arange(T*K)],np.r_[n+rr,n+T+rr])),(T*K,n+2*T)); r=linprog(np.r_[m.c,np.zeros(T),np.full(T,kap)],A_ub=sp.vstack([A1[up],-A1[dn],tan]),b_ub=np.r_[hi[up],-lo[dn],dr(q)*q-r_(q)],A_eq=A1[eq],b_eq=lo[eq],bounds=np.r_[np.c_[np.zeros(n),m.ub],np.tile([.5,4.4],(T,1)),np.tile([0,np.inf],(T,1))],method='highs'); return r.x[n:n+T],r.fun
if 'prep' not in R:
    Wt={d:wt(d) for d in range(ND)}; kap=np.mean([Wt[d].sum() for d in TR])/.1; p0=norm.sf(RHO); P={d:.5*p0+.5*Wt[d]/kap for d in range(ND)}; S_price={d:norm.isf(np.clip(P[d],1e-5,.4)) for d in TE}; Q={d:relax(d,kap)[0] for d in range(ND)}; S_fix=norm.isf(np.exp(np.mean([np.log(norm.sf(Q[d])) for d in TR],0)))
    R['prep']=dict(W=Wt,kap=kap,S=dict(equal={d:np.full(24,RHO) for d in TE},fixed={d:S_fix for d in TE},price=S_price,relax={d:Q[d] for d in TE}),days=days); pickle.dump(R,open(fn,'wb'))
S,kap=R['prep']['S'],R['prep']['kap']; FR=(.4,.55,.7,.85,1.05,1.3)
for d in TE:
    D,sg=days[d]
    if ('zero',d) not in R: R['zero',d]=m.ip(D,0*sg,gap=GAP)[0]
    for k in S:
        for f in FR:
            if (k,f,d) in R: continue
            if time.time()-T0>150: pickle.dump(R,open(fn,'wb')); print('partial',len(R)); sys.exit(3)
            c,sl,lb,_=m.ip(D,f*S[k][d]*sg,gap=GAP); R[k,f,d]=(c,sl/sg,lb)
    for f in (.4,.8,1.5,3.):
        if ('best',f,d) in R: continue
        if time.time()-T0>150: pickle.dump(R,open(fn,'wb')); print('partial',len(R)); sys.exit(3)
        c,sl,s,lb=m.split(D,sg,f*kap,PTS,r_,dr,smin=.5,smax=4.4,gap=GAP,tl=12); R['best',f,d]=(c,sl/sg,lb)
pickle.dump(R,open(fn,'wb')); print('done',cp_,seed,len(R),'%.0fs'%(time.time()-T0))
