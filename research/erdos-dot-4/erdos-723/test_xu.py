from itertools import product
from math import isqrt
def vectors(d):
    s=17*d*d
    r=isqrt(s)
    out=[]
    for v in product(range(-r,r+1),repeat=4):
        t=s-sum(x*x for x in v)
        if t>=0 and (u:=isqrt(t))**2==t:
            out.append(v+(u,))
            if u:out.append(v+(-u,))
    return out
def dot(u,v):return sum(x*y for x,y in zip(u,v))
for d in range(1,5):
    vs=vectors(d); target=5*d*d
    for a in vs:
        if min(a)<0 or list(a)!=sorted(a,reverse=True):continue
        cand=[b for b in vs if dot(a,b)==target]
        for i,b in enumerate(cand):
            for c in cand[i+1:]:
                if dot(b,c)==target and all(len(set(col))>1 for col in zip(a,b,c)):
                    print(d,a,b,c);raise SystemExit
else: print('no witness')
