from collections import Counter
from itertools import combinations
V=range(7)
S=[frozenset(y for y in V if (y-x)%7 in (0,2,5)) for x in V]
T=list(map(frozenset,combinations(V,3)))
P={t:frozenset(i for i,x in enumerate(S) if len(t&x)>=2) for t in T}
I=[frozenset(z) for k in (1,2,3) for z in combinations(V,k) if all((i+1)%7 not in z for i in z)]
def good(a,b):
    return not a&b and all(i in a|b or (i+1)%7 in a|b for i in V)
if __name__=='__main__':
 print('n',len(I),Counter(len(a) for a in P.values()),Counter(P.values()).most_common(4))
 for a in [I[0],I[7],I[8],I[-1]]:
    print('profile',sorted(a),'members',[sorted(t) for t,p in P.items() if p==a],'neighbors', [sorted(b) for b in I if good(a,b)])
 print('O4 classes')
 for t,a in P.items():
    if 0 in a and sum(a)%2==0:
        print(sorted(t),'A',sorted(a),'B',[sorted(P[u]) for u in T if not t&u])
