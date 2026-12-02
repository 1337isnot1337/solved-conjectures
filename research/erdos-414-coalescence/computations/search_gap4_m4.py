from itertools import combinations,product
from math import gcd,lcm
def fac(n):
    d=2; ans={}
    while d*d<=n:
        while n%d==0:
            ans[d]=ans.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1: ans[n]=1
    return ans
def tau(n):
    a=1
    for v in fac(n).values(): a*=v+1
    return a
from functools import lru_cache
tau=lru_cache(None)(tau)
def states(a,b,c,d):
    vals=[a,b,c]
    pairs=list(combinations(range(3),2))
    rows=[[] for i in vals]
    for i,j in pairs:
        rows[j].append(d*vals[i]//(vals[j]-vals[i]))
        rows[i].append(d*vals[j]//(vals[j]-vals[i]))
    opts=[]
    for i,(x,y) in enumerate(rows):
        forbidden=vals[i]
        for j in range(3):
            if i!=j: forbidden*=abs(vals[i]-vals[j])
        ps=[p for p in fac(x*y) if forbidden%p]
        labels={}
        for powers in product(range(4),repeat=len(ps)):
            r=1
            for p,e in zip(ps,powers): r*=p**e
            key=tau(x*r),tau(y*r)
            if key not in labels: labels[key]=r
        opts.append([(u,v,r) for (u,v),r in labels.items()])
    return opts
for a,b,c in combinations(range(1,130),3):
    if len({x & -x for x in (a,b,c)})<3: continue
    if gcd(gcd(a,b),c)>1 or any(4*x%(y-x) for x,y in ((a,b),(a,c),(b,c))): continue
    for (B,G,r1),(A,E,r2),(F,C,r3) in product(*states(a,b,c,4)):
        if gcd(r1*r2,r3)>1 or gcd(r1,r2)>1: continue
        det=F*E*B-A*C*G
        num=A*C-F*(A+E)
        if det:
            if num%det: continue
            candidates=[num//det]
        elif num==0: candidates=range(1,151)
        else: continue
        for e1 in candidates:
            if e1<=0: continue
            e2,rm=divmod(1+B*e1,A)
            if rm or e2<=0: continue
            e3,rm=divmod(1+E*e2,C)
            if rm or e3<=0:continue
            assert F*e3-G*e1==1
            print((a,b,c),(r1,r2,r3),(e1,e2,e3),flush=True);raise SystemExit
print('none')
