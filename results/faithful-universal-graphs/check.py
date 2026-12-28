"""Finite checks for PROOF.md (faithful universal graphs).
1. t=4, k=2: for all pairs of words and all placements of the second graph that
   agree on v_0,v_1,v_2 and on the last vertex, the union of the two graphs has a
   K_4 minor unless the words are equal and the placements are equal.
2. The branch sets of Lemma 4 and Lemma 5 for random matrices.
"""
import itertools, random, sys, math

if not __debug__:
    raise SystemExit("Run without -O so that the assertions are checked.")

def kpath(u,k):
    E=set(); Z=list(range(k+1))
    for a,b in itertools.combinations(Z,2): E.add((a,b))
    for s,l in enumerate(u,1):
        z=Z[l]; Z=[x for x in Z if x!=z]
        v=k+s
        for x in Z: E.add((x,v))
        Z.append(v)
    return E,k+1+len(u)
def has_k4(edges):
    # K4-minor-free iff reducible to nothing by removing vertices of degree <=2 (joining the two neighbours)
    A={}
    for a,b in edges: A.setdefault(a,set()).add(b); A.setdefault(b,set()).add(a)
    st=[v for v in A if len(A[v])<=2]
    while st:
        v=st.pop()
        if v not in A or len(A[v])>2: continue
        N=list(A.pop(v))
        for x in N: A[x].discard(v)
        if len(N)==2:
            a,b=N; A[a].add(b); A[b].add(a)
        st+= [x for x in N if x in A and len(A[x])<=2]
    return bool(A)
def part1(n,extra):
    k=2; cnt=eq=0
    words=list(itertools.product(range(k),repeat=n-k-1))
    G={u:kpath(u,k)[0] for u in words}
    free=[v for v in range(k+1,n-1)]           # images are free, others fixed
    V=free+[n+i for i in range(extra)]
    for u in words:
        assert not has_k4(G[u])
        for w in words:
            for im in itertools.permutations(V,len(free)):
                f=list(range(n))
                for a,b in zip(free,im): f[a]=b
                E=set(G[u])|{tuple(sorted((f[a],f[b]))) for a,b in G[w]}
                h=has_k4(E); cnt+=1
                same=(u==w and list(im)==free)
                if same: eq+=1; assert not h
                else: assert h,(u,w,im)
    print("k=2 n=%d extra=%d pairs checked %d, equal %d"%(n,extra,cnt,eq))
def match(F,adj):
    M={}
    def go(x,seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in M or go(M[y],seen): M[y]=x; return True
        return False
    sys.setrecursionlimit(10000)
    for x in F:
        if not go(x,set()): return None
    return {x:y for y,x in M.items()}
def verify(sets,adj):
    # sets disjoint, connected, pairwise adjacent
    own={}
    for i,s in enumerate(sets):
        for v in s: assert v not in own; own[v]=i
        s=set(s); st=[next(iter(s))]; seen=set(st)
        while st:
            v=st.pop()
            for x in adj[v]&s:
                if x not in seen: seen.add(x); st.append(x)
        assert seen==s
    for i,s in enumerate(sets):
        nb=set()
        for v in s: nb|={own[x] for x in adj[v] if x in own}
        assert len(nb|{i})==len(sets)
def lemma5(q,kap,m,i,rng):
    # chain with m+1 cliques, kap jump edges from left of A_i to right of A_i
    n=q*(m+1); V=lambda l,x:l*q+x
    adj=[set() for _ in range(n)]
    def add(a,b): adj[a].add(b); adj[b].add(a)
    for l in range(m+1):
        for x,y in itertools.combinations(range(q),2): add(V(l,x),V(l,y))
        if l:
            for x in range(q):
                for y in range(q):
                    if rng.random()<.5: add(V(l-1,x),V(l,y))
    L=rng.sample(range(0,i*q),kap); R=rng.sample(range((i+1)*q,n),kap)
    base=[set(s) for s in adj]
    for a,b in zip(L,R): add(a,b)
    # simple greedy linking layer by layer: move each path to the next clique with a matching
    def greedy(src,order):
        paths={s:[s] for s in src}
        for idx,l in enumerate(order[:-1]):
            here=[s for s in src if paths[s][-1]//q==l]
            nl=order[idx+1]
            busy={v for p in paths.values() for v in p}
            ad={paths[s][-1]:[y for y in base[paths[s][-1]] if y//q==nl and y not in busy] for s in here}
            M=match(list(ad),ad); assert M is not None
            for s in here: paths[s].append(M[paths[s][-1]])
        return paths
    PL=greedy(L,list(range(0,i))); PR=greedy(R,list(range(m,i,-1)))
    # truncate: starts already in target clique are single; other starts of the target clique are avoided by 'busy'
    J=[set(PL[a])|set(PR[b]) for a,b in zip(L,R)]
    P=[v for v in range((i-1)*q,i*q) if not any(v in j for j in J)]
    Rr=[v for v in range((i+1)*q,(i+2)*q) if not any(v in j for j in J)]
    assert len(P)==len(Rr)==q-kap
    Q=set(range(i*q,(i+1)*q))
    M1=match(Rr,{y:list(base[y]&Q) for y in Rr}); assert M1
    D=[z for z in Q if z not in M1.values()]; Ps=set(P)
    M2=match(D,{z:list(base[z]&Ps) for z in D}); assert M2
    sets=J+[{y,z} for y,z in M1.items()]+[{z,x} for z,x in M2.items()]
    assert len(sets)==q+kap
    verify(sets,adj)
def lemma4(q,kap,b,eps,rng):
    # M random, then zeros removed until about eps q^2 remain
    adj=[set() for _ in range(2*q)]
    for o in (0,q):
        for x,y in itertools.combinations(range(q),2): adj[o+x].add(o+y); adj[o+y].add(o+x)
    for x in range(q):
        for y in range(q):
            if rng.random()>eps: adj[x].add(q+y); adj[q+y].add(x)
    S=rng.sample(range(q,2*q),kap*b); Sj=[set(S[j*b:(j+1)*b]) for j in range(kap)]
    F=[p for p in range(q) if any(not(adj[p]&s) for s in Sj)]; O=set(range(q,2*q))-set(S)
    M=match(F,{p:list(adj[p]&O) for p in F}); assert M is not None
    sets=Sj+[{p} for p in range(q) if p not in M]+[{p,o} for p,o in M.items()]
    assert len(sets)==q+kap; verify(sets,adj); return len(F)
if __name__=="__main__":
    part1(5,2); part1(6,2); part1(7,1)
    rng=random.Random(8)
    for q,kap,m,i in [(40,8,4,2),(60,12,5,1),(60,12,5,3),(80,20,6,4),(80,20,3,1)]:
        for _ in range(3): lemma5(q,kap,m,i,rng)
    print("Lemma 5 models ok")
    for q,kap,b,e in [(80,10,2,.02),(120,15,2,.05),(160,20,2,.05)]:
        print("Lemma 4 model ok, |F| =",lemma4(q,kap,b,e,rng))
