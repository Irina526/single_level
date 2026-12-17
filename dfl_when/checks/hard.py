# usage: python hard.py ; checks the reduction in Theorem 9 by listing every decision of small random cases (1 second).
# Subset sum (a, B) becomes items 2a_1..2a_n and one extra item 2B-1, with target sum 2B. The one-size decision is then always known: the extra item alone, with option 2.
# Claim: unequal protection beats the calibrated one size if and only if some subset of a sums to B.
import itertools, math, random
Q=lambda s: .5*math.erfc(s/math.sqrt(2)); eps=.10; opts=[(0,0.),(1,1.),(1.3,1.5)]                  # load, value of the choice in block 2
def case(a,B):
    items=[2*x for x in a]+[2*B-1]; T=2*B; D=[]
    for z in itertools.product((0,1),repeat=len(items)):
        q=sum(x*y for x,y in zip(items,z))
        for o,(load,val) in enumerate(opts): s=(T+1.5-q,3-load); D.append((q+val,s,1-(1-Q(s[0]))*(1-Q(s[1])),z,o))
    sizes=sorted({round(min(d[1]),9) for d in D})                                              # the one-size decision changes only at these sizes
    one=None
    for rho in sizes:                                                                          # smallest size whose best decision meets the target
        F=[d for d in D if min(d[1])>=rho-1e-9]; best=max(F,key=lambda d:d[0])
        if best[2]<=eps and (one is None or best[0]>one[0]): one=best
    opt=max((d for d in D if d[2]<=eps),key=lambda d:d[0]); known=tuple([0]*len(a)+[1])
    return opt[0]>one[0]+1e-9, any(sum(c)==B for r in range(len(a)+1) for c in itertools.combinations(a,r)), one[3]==known and one[4]==2
random.seed(0); n=ok=yes=kn=0
for _ in range(400):
    a=[random.randint(1,30) for _ in range(random.randint(3,6))]; B=random.randint(3,sum(a)); h,s,k=case(a,B); n+=1; ok+=h==s; yes+=s; kn+=k
print(f'{n} random cases, {yes} with a subset that sums to B: "unequal protection helps" = "subset exists" in {ok}; the one-size decision is the extra item with option 2 in {kn}')
