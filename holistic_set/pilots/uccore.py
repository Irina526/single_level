# Unit commitment, classic 10-unit 24-hour system (Kazarlis, Bakirtzis, Petridis 1996). Uncertain demand: hourly capacity limits  sum_i Pmax_i u_it >= D_t + e_t,  e_t ~ N(0, sg_t^2), all 24 hours jointly.
# Spreads do not depend on the decision, so the certificate of theory.md Section 1 applies (plus the integrality gap).
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp,linprog,LinearConstraint,Bounds
PM=np.array([455,455,130,130,162,80,85,55,55,55.]); PN=np.array([150,150,20,20,25,20,25,10,10,10.]); CA=np.array([1000,970,700,680,450,370,480,660,665,670.]); CB=np.array([16.19,17.26,16.60,16.50,19.70,22.26,27.74,25.92,27.27,27.79]); CC_=np.array([.00048,.00031,.002,.00211,.00398,.00712,.00079,.00413,.00222,.00173])
UT=np.array([8,8,5,5,6,3,3,1,1,1]); SC=np.array([4500,5000,550,560,900,170,260,30,30,30.]); CS=np.array([9000,10000,1100,1120,1800,340,520,60,60,60.]); CH=np.array([5,5,4,4,4,2,2,0,0,0]); ON0=np.array([1,1,0,0,0,0,0,0,0,0])
D0=np.array([700,750,850,950,1000,1100,1150,1200,1300,1400,1450,1500,1400,1300,1200,1050,1000,1100,1200,1400,1300,1100,900,800.]); NT_=24
class UC:
    def __init__(s,copies=1,seg=1):                                               # variables u,v,w (unit x hour) and p (unit x hour x segment, above Pmin)
        r=lambda a: np.tile(a,copies); s.PM,s.PN,s.CA,s.CB,s.CC,s.UT,s.SC,s.ON=map(r,(PM,PN,CA,CB,CC_,UT,SC,ON0)); s.CS=r(CS); G=s.G=len(s.PM); T=NT_; s.seg=seg; s.N=G*T*(3+seg); U=lambda i,t: i*T+t; V=lambda i,t: G*T+i*T+t; W=lambda i,t: 2*G*T+i*T+t; Pp=lambda i,t,k: (3+k)*G*T+i*T+t
        R=[];C=[];A=[];lo=[];hi=[]; m=0
        def add(cols,vals,l,h):
            nonlocal m
            R.extend([m]*len(cols)); C.extend(cols); A.extend(vals); lo.append(l); hi.append(h); m+=1
        for i in range(G):
            for t in range(T):
                if t: add([U(i,t),U(i,t-1),V(i,t),W(i,t)],[1,-1,-1,1],0,0)
                else: add([U(i,0),V(i,0),W(i,0)],[1,-1,1],s.ON[i],s.ON[i])
                k=range(max(0,t-s.UT[i]+1),t+1); add([V(i,q) for q in k]+[U(i,t)],[1]*len(k)+[-1],-np.inf,0); add([W(i,q) for q in k]+[U(i,t)],[1]*len(k)+[1],-np.inf,1)
                for g in range(seg): add([Pp(i,t,g),U(i,t)],[1,-(s.PM[i]-s.PN[i])/seg],-np.inf,0)
        s.m0=m
        for t in range(T): add([U(i,t) for i in range(G)]+[Pp(i,t,g) for i in range(G) for g in range(seg)],list(s.PN)+[1]*(G*seg),0,0)                # balance = D_t
        s.m1=m
        for t in range(T): add([U(i,t) for i in range(G)],list(s.PM),0,np.inf)                                                                          # capacity >= D_t + margin_t
        s.A=sp.csr_matrix((A,(R,C)),(m,s.N)); s.lo,s.hi=np.array(lo,float),np.array(hi,float); c=np.zeros(s.N); f=lambda i,p: s.CA[i]+s.CB[i]*p+s.CC[i]*p*p
        for i in range(G):
            br=np.linspace(s.PN[i],s.PM[i],seg+1); c[i*T:(i+1)*T]=f(i,s.PN[i]); c[G*T+i*T:G*T+(i+1)*T]=s.SC[i]
            for g in range(seg): c[(3+g)*G*T+i*T:(3+g)*G*T+(i+1)*T]=(f(i,br[g+1])-f(i,br[g]))/(br[g+1]-br[g])
        s.c=c; s.integ=np.r_[np.ones(2*G*T),np.zeros(s.N-2*G*T)]; s.ub=np.r_[np.ones(3*G*T),np.full(s.N-3*G*T,np.inf)]
    def rhs(s,D,mar): lo,hi=s.lo.copy(),s.hi.copy(); lo[s.m0:s.m1]=hi[s.m0:s.m1]=D; lo[s.m1:]=D+mar; return lo,hi
    def ip(s,D,mar,gap=5e-4,tl=20): lo,hi=s.rhs(D,np.minimum(mar,.985*s.PM.sum()-D)); r=milp(s.c,constraints=LinearConstraint(s.A,lo,hi),integrality=s.integ,bounds=Bounds(0,s.ub),options=dict(mip_rel_gap=gap,time_limit=tl)); u=np.round(r.x[:s.G*NT_]).reshape(s.G,NT_); return r.fun,s.PM@u-D,r.mip_dual_bound,r.x            # cost, slack capacity per hour, bound
    def lprel(s,D,mar):
        lo,hi=s.rhs(D,np.minimum(mar,.985*s.PM.sum()-D)); eq=lo==hi; A=s.A; up=np.isfinite(hi)&~eq; dn=np.isfinite(lo)&~eq; r=linprog(s.c,A_ub=sp.vstack([A[up],-A[dn]]),b_ub=np.r_[hi[up],-lo[dn]],A_eq=A[eq],b_eq=lo[eq],bounds=np.c_[np.zeros(s.N),s.ub],method='highs'); y=-r.ineqlin.marginals; return r.fun,y[-NT_:]
    def split(s,D,sg,kap,pts,risk,drisk,smin=0.,smax=4.5,gap=1e-3,tl=40):          # min cost + kap*sum_t risk(s_t), margin_t = s_t*sg_t : best unequal protection at one price of risk
        T=NT_; n=s.N; lo,hi=s.rhs(D,np.zeros(T)); E=sp.csr_matrix((-sg,(np.arange(s.m1,s.m1+T),np.arange(T))),(s.A.shape[0],T)); A1=sp.hstack([s.A,E,sp.csr_matrix((s.A.shape[0],T))]); K=len(pts); rr=np.repeat(np.arange(T),K); q=np.tile(pts,T); tan=sp.csr_matrix((np.r_[-drisk(q),np.ones(T*K)],(np.r_[np.arange(T*K),np.arange(T*K)],np.r_[n+rr,n+T+rr])),(T*K,n+2*T)); tl_=risk(q)-drisk(q)*q
        r=milp(np.r_[s.c,np.zeros(T),np.full(T,kap)],constraints=LinearConstraint(sp.vstack([A1,tan]).tocsr(),np.r_[lo,tl_],np.r_[hi,np.full(T*K,np.inf)]),integrality=np.r_[s.integ,np.zeros(2*T)],bounds=Bounds(np.r_[np.zeros(n),np.full(T,smin),np.zeros(T)],np.r_[s.ub,np.full(T,smax),np.full(T,np.inf)]),options=dict(mip_rel_gap=gap,time_limit=tl)); u=np.round(r.x[:s.G*T]).reshape(s.G,T); return s.c@r.x[:n],s.PM@u-D,r.x[n:n+T],r.mip_dual_bound
if __name__=='__main__':
    import time
    for cp_,sg_ in ((1,4),(1,1)):
        m=UC(cp_,sg_); D=D0*cp_; t=time.time(); r=m.ip(D,.1*D,tl=60); l=m.lprel(D,.1*D); u=np.round(r[3][:m.G*24]).reshape(m.G,24); cold=0
        for i in range(m.G):                                                      # add cold-start surcharge of the returned schedule to compare with the literature optimum 563,938 (10 units, 10% reserve, quadratic cost, hot/cold starts)
            off=0 if m.ON[i] else [0,0,5,5,6,3,3,1,1,1][i%10]
            for h in range(24):
                if u[i,h]: cold+=(m.CS[i]-m.SC[i]) if (off>0 and off>m.UT[i]+np.tile(CH,cp_)[i]) else 0; off=0
                else: off+=1
        print('units %d segments %d | cost %.0f + cold-start extra %.0f (literature 563,938) | LP relaxation %.0f (gap %.2f%%) | hours with a positive price %d | %.1fs'%(m.G,sg_,r[0],cold,l[0],100*(r[0]/l[0]-1),(l[1]>1e-6).sum(),time.time()-t),flush=True)
