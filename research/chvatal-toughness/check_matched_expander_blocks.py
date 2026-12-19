from itertools import combinations
from fractions import Fraction
from functools import lru_cache
from random import Random

def edge(a,b):return tuple(sorted((a,b)))

@lru_cache(None)
def vcover(F):
    if not F:return frozenset()
    a,b=F[0]
    return min((vcover(tuple(e for e in F if z not in e))|{z} for z in (a,b)),key=len)

def independent_reps(L,F):
    E=[set() for _ in range(1+max((u for T in L for u in T),default=0))]
    for a,b in F:
        if a<len(E) and b<len(E):
            E[a].add(b);E[b].add(a)
    def visit(i,seen):
        if i==len(L):return set(seen)
        for u in sorted(L[i]):
            if not E[u]&seen:
                ans=visit(i+1,seen|{u})
                if ans is not None:return ans
    return visit(0,set())

rng=Random(20261214)
repairs=explosions=changes=0
for h in (1,2,3):
    for _ in range(180):
        s=2*h+rng.randint(0,1);p=rng.randint(2,4)
        parts=[set(range(s*i,s*(i+1))) for i in range(p)]
        V=list(range(s*p))
        F=set()
        for j in range(h):
            O=rng.sample(V,len(V))
            F|={edge(a,b) for a,b in zip(O[::2],O[1::2]) if a//s!=b//s}
        U=tuple(sorted(F))
        C=vcover(U)
        good=[A-C if len(A-C)>=2*h else A for A in parts]
        W=independent_reps(good,F)
        assert W is not None and all(len(A&W)==1 for A in parts)
        X=(C-W)|{b for a,b in F if a in W and b not in C}|{a for a,b in F if b in W and a not in C}
        assert not X&W
        assert all(a in X or b in X for a,b in F)
        assert len(X)<=Fraction(s-h,s-2*h+1)*len(C)
        if C!=X:changes+=1
        repairs+=1
        if h==2:
            for e,f in combinations(U,2):
                if len(set(e+f))!=3:continue
                T=set(e+f)
                P=tuple(g for g in U if not T&set(g) or (g not in (e,f) and rng.random()<.5))
                assert len(C)<=len(vcover(P))+2,(U,e,f,P)
                explosions+=1
print(f"Checked {repairs} cover repairs ({changes} adjusted a minimum cover) "
      f"and {explosions} sampled sparse-conflict explosions.")
