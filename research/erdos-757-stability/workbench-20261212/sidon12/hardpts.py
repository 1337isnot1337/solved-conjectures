from pot import de
from wprobe import *
def ta(H):
    d,P,s=shad(H)
    V=[v for v in d if d[v]==2]
    cnt=Counter()
    for a,b,c in combinations(V,3):
        if s[a]&s[b]&s[c]:continue
        cnt['triple',sum(1 for u,v in combinations([a,b,c],2) if u|v not in P)]+=1
    for a,b in combinations(V,2):
        for p in P:
            c,e=bits(p)
            if (a|b)&p or max(d[c],d[e])>2:continue
            if not s[a]&s[b]&(s[c]|s[e]):cnt['two',int(a|b not in P)]+=1
    return tuple(sorted(cnt.items()))
C=Counter()
for n,m,t,H in cases11():
    v=8*n+7*m+4-33*t
    if v>3 or max(de(H).values())>3 or min(de(H).values())<2:continue
    E=tuple(sum(1<<i for i in e) for e in H)
    C[n,v,ta(E)]+=1
    covers.cache_clear()
print(C)

