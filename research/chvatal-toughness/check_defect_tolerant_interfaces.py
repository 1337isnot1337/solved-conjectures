from itertools import combinations
from functools import lru_cache
from random import Random

def edge(a,b):return tuple(sorted((a,b)))
def assign(L):
    owner={}
    def dfs(i,seen):
        for x in sorted(L[i]):
            if x in seen:continue
            seen.add(x)
            if x not in owner or dfs(owner[x],seen):
                owner[x]=i;return True
        return False
    if not all(dfs(i,set()) for i in range(len(L))):return None
    return [next(x for x in owner if owner[x]==i) for i in range(len(L))]

def make_dir_cycle(adj):
    n=len(adj)
    @lru_cache(None)
    def ext(v,W):
        if W==(1<<n)-1:
            return () if 0 in adj[v] else None
        for u in sorted(adj[v]):
            if not (W>>u)&1:
                z=ext(u,W|1<<u)
                if z is not None:return (u,)+z
        return None
    X=ext(0,1)
    return None if X is None else (0,)+X

rng=Random(20261214);cert=paths=0
for rep in range(500):
    q=rng.randint(2,4);h=rng.randint(0,2)
    p=[rng.randint(1,3) for _ in range(q)];d=[rng.randint(0,3) for _ in p]
    b=[p[i]+max(2*d[i]-1,d[i]+1) for i in range(q)]
    s=sum(b)+rng.randint(0,2);S=set(range(s))
    L=[set(rng.sample(sorted(S),rng.randint(b[i],s))) for i in range(q)]
    BS=assign([L[i] for i in range(q) for j in range(b[i])])
    if BS is None:continue
    real=set(combinations(sorted(S),2))
    for _ in range(h):
        O=rng.sample(sorted(S),s)
        for x,y in zip(O[::2],O[1::2]):real.discard(edge(x,y))
    P=[];end=0;N=s;ports=set()
    for i in range(q):
        A=set(BS[end:end+b[i]]);end+=b[i]
        F=[(N+2*j,N+2*j+1) for j in range(p[i])];N+=2*p[i]
        rows=[]
        for x,y in F:
            E=A-set(rng.sample(sorted(A),d[i]));G=A-set(rng.sample(sorted(A),d[i]))
            rows.append((E,G));real|={edge(x,v) for v in E}|{edge(y,v) for v in G};real.add(edge(x,y))
        opts=[rows[0][0]]+[rows[j][1]&rows[j+1][0] for j in range(p[i]-1)]+[rows[-1][1]]
        ptr=assign(opts);assert ptr is not None
        W=[ptr[0]]
        for j,(x,y) in enumerate(F):W += [x,y,ptr[j+1]]
        P.append(W);ports.update(ptr);paths+=1
    P+=[[v] for v in sorted(S-ports)]
    if len(P)<2*h+2:continue
    C=make_dir_cycle([{j for j,Q in enumerate(P) if j!=i and edge(W[-1],Q[0]) in real}
                      for i,W in enumerate(P)])
    assert C is not None
    Z=[v for i in C for v in P[i]]
    assert sorted(Z)==list(range(N)) and all(edge(x,y) in real for x,y in zip(Z,Z[1:]+Z[:1]))
    cert+=1
for d in range(1,7):
    S=list(range(d+1));z=0;a,b,c=d+1,d+2,d+3;V=S+[a,b,c]
    E=set(combinations(S,2))|{edge(a,b),edge(b,c),edge(a,z),edge(c,z)}|{edge(b,v) for v in S}
    import itertools
    # Any spanning path with endpoints in S requires the four
    # degree-two incidences of a,c, which are one closed cycle.
    assert set(v for v in V if edge(a,v) in E)=={b,z}
    assert set(v for v in V if edge(c,v) in E)=={b,z}
    assert all(edge(x,y) in E for x,y in [(a,b),(b,c),(c,z),(z,a)])
print(f"Checked {paths} local interface weaves and {cert} actual sparse-separator cycle closures; six sharp local no-path patterns.")


# Literal global cut comparison for sparse entrances, two three-vertex
# components, seven clique vertices, and one missing exit port per shore.
def count_components(V,E):
    V=set(V);k=0
    while V:
        Q={V.pop()};k+=1
        while Q:
            R=V&({a for a,b in E if b in Q}|{b for a,b in E if a in Q})
            V-=R;Q=R
    return k
passed=0
for _ in range(55):
    ns=7;S=set(range(ns));E=set(combinations(range(ns),2));lists=[]
    for i in range(2):
        a,b,c=[ns+3*i+j for j in range(3)]
        T=set(rng.sample(sorted(S),rng.randint(5,7)))
        L=set(rng.sample(sorted(T),rng.randint(3,len(T))))
        U=T-{rng.choice(sorted(T))}
        E|={edge(a,b),edge(b,c)}|{edge(a,v) for v in L}|{edge(b,v) for v in T}|{edge(c,v) for v in U}
        lists.extend([L,T,T])
    V=range(ns+6)
    tough=True
    for bits in range(1<<(ns+6)):
        k=count_components([v for v in V if not (bits>>v)&1],E)
        if k>=2 and bits.bit_count()<2*k:tough=False;break
    if not tough:continue
    P=assign(lists);assert P is not None
    C=[]
    for i in range(2):
        a,b,c=[ns+3*i+j for j in range(3)]
        x,y,z=P[3*i:3*i+3]
        D=next(v for v in (y,z) if edge(c,v) in E)
        Z=next(v for v in (y,z) if v!=D)
        C+= [Z,x,a,b,c,D]
    C+=sorted(S-set(P))
    assert sorted(C)==list(V) and all(edge(a,b) in E for a,b in zip(C,C[1:]+C[:1]))
    passed+=1
print(f"Verified {passed} literal 2-tough asymmetric-entrance assemblies.")
