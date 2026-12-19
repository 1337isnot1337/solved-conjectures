from itertools import combinations

def subsets(V):
    V=tuple(V)
    for k in range(len(V)+1):
        for q in combinations(V,k):
            yield set(q)

def ext(E,X):
    return {v for a,b in E for u,v in ((a,b),(b,a)) if u in X and v not in X}

def ncomponents(V,E):
    V=set(V);k=0
    while V:
        Q={V.pop()};k+=1
        while Q:
            nxt=ext(E,Q)&V
            V-=nxt;Q=nxt
    return k

V=set(range(5));edges=list(combinations(sorted(V),2));graphs=cuts=identities=0
for mask in range(1<<len(edges)):
    E={e for i,e in enumerate(edges) if mask>>i&1}
    for X in subsets(V):
        if not X:continue
        B=ext(E,X)
        A=V-X-B
        if not A:continue
        T=X|B|{5}
        F={e for e in E if set(e)<=X|B}|set(combinations(sorted(B|{5}),2))
        graphs+=1
        for S in subsets(T):
            cj=ncomponents(T-S,F)
            if cj>=2:
                assert ncomponents(V-S,E)>=cj,(E,X,S,cj)
                cuts+=1
        for Y in subsets(V-X):
            assert ext(E,X|Y)==(B-Y)|(ext(E,Y)-B-X)
            assert not (B-Y)&(ext(E,Y)-B-X)
            identities+=1
print(f"Checked {graphs} clique-boundary torsos, {cuts} disconnected torso cuts "
      f"and {identities} exact exterior neighborhood identities.")
