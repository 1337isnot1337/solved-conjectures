from check_thirty_three import *
from collections import Counter

def hard_groups(H):
    W=boundary(H)
    s=shadows(H)
    P={pq:s[p]|s[q] for pq in pairs(H,W) for p,q in [tuple(bits(pq))]}
    for a,b in combinations(P,2):
        if a&b:continue
        for x in W:
            if (a|b)&x or P[a]&P[b]&s[x]: continue
            yield x,a,b

def trial(H):
    d=degree(H)
    Z=sum(boundary(H)); leaf,=[x for x in d if d[x]==1]
    groups=list(hard_groups(H));S=set()
    for g in groups:
        S.add(sum(g))
    P=Counter()
    for a,b in combinations(sorted(S),2):
        if (a&b)&~leaf:continue
        t=(Z&~(a|b))|(leaf if not a&b else 0)
        if t in S:
            assert a&leaf or b&leaf
            P['part']+=1
    return len(groups),len(S),P['part']

if __name__=='__main__':
 C=Counter()
 for fam,H in parts():
    if fam in 'XY':
        C[(fam,*trial(H))]+=1
        covers.cache_clear()
 print(C)
