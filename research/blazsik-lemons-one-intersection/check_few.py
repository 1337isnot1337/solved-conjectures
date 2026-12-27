# brute force: every type with members of size 2,3 on n<=6 points (maximal ones suffice) lies above a matching;
# and complements of Fano lines do not.
from itertools import combinations
import sys
sys.setrecursionlimit(10000)
def matchings(vs):
    if len(vs)<2: yield []; return
    a,*r=vs
    yield from matchings(r)
    for i,b in enumerate(r):
        for m in matchings(r[:i]+r[i+1:]): yield [frozenset((a,b))]+m
def above(T,vs): return any(all(any(p<=e for p in m) for e in T) for m in matchings(vs))
for n in (3,4,5,6):
    E=[frozenset(c) for s in (2,3) for c in combinations(range(n),s)]
    ok={(e,f):len(e&f)!=1 for e in E for f in E}
    cnt=[0,0]
    def bk(R,P,X):  # maximal cliques in the compatibility graph
        if not P and not X:
            cnt[0]+=1
            if not above(R,sorted(set().union(*R))): cnt[1]+=1
            return
        u=max(P|X,key=lambda u:sum(ok[u,w] for w in P))
        for v in [v for v in P if v==u or not ok[u,v]]:
            N={w for w in E if w!=v and ok[v,w]}
            bk(R+[v],P&N,X&N); P=P-{v}; X=X|{v}
    bk([],set(E),set()); print(n,'maximal types',cnt[0],'without matching',cnt[1])
L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]
F=[frozenset(range(7))-l for l in L]
print('Fano complements: type',all(len(a&b)!=1 for a in F for b in F),'above a matching',above(F,list(range(7))))
