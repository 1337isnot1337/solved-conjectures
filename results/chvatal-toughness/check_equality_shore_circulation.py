"""Literal replay for the all-equality complete-interface slot certificates."""
from itertools import product, permutations
from random import Random
from collections import deque

def reserve(B, P):
    q = len(B)
    return min(len(set.union(*(B[i] for i in range(q) if m >> i & 1)) -
                   set.union(*(P[i] for i in range(q) if m >> i & 1)))
               for m in range(1, (1 << q)-1))

def support(B, P, used=frozenset()):
    return [{j: sorted((B[i] & P[j]) - used) for j in range(len(P))
             if j != i and (B[i] & P[j]) - used} for i in range(len(P))]

def three(B,P):
    D=support(B,P)
    for a,b,c in permutations(range(3)):
        if b in D[a] and c in D[b] and a in D[c]:
            return [(i,j,D[i][j][0]) for i,j in ((a,b),(b,c),(c,a))],False
    (a,c),= [(i,j) for i in range(3) for j in range(i+1,3)
             if j not in D[i] and i not in D[j]]
    b=3-a-c
    u,v=next((u,v) for u,v in product(D[a][b],D[c][b]) if u!=v)
    return [(a,b,u),(c,b,v),(b,a,D[b][a][0]),(b,c,D[b][c][0])],True

def augment(B,P,t):
    q=len(B); K={0}; out=[]; used=set()
    assert reserve(B,P)>=t > q*(q-1)//2-1
    while len(K)<q:
        k=len(K)
        assert len(out)<=k*(k+1)//2-1 < t
        D=support(B,P,used)
        a,b=next((a,b) for a in sorted(K) for b in D[a] if b not in K)
        queue=deque([(b,)]); seen={b}
        while queue:
            path=queue.popleft()
            if path[-1]==a: break
            for x in D[path[-1]]:
                if x not in seen:
                    seen.add(x); queue.append((*path,x))
        else: raise AssertionError('strong cut reserve lost')
        route=(a,*path)
        for i,j in zip(route,route[1:]):
            v=D[i][j][0]
            assert v not in used
            used.add(v)
            out.append((i,j,v))
        K.update(path)
        k=len(K)
        assert len(out)<=k*(k+1)//2-1
    return out

def physical(B,P,arcs):
    q=len(P); cross=list(arcs); used=set()
    for i,j,s in cross:
        assert i!=j and s in B[i]&P[j] and s not in used
        used.add(s)
    arcs=cross+[(i,i,s) for i in range(q) for s in sorted(P[i]-used)]
    out=[[] for _ in P]; inc=[0]*q
    for i,j,s in arcs: out[i].append((i,j,s)); inc[j]+=1
    assert [len(x) for x in out]==inc==[len(x) for x in P]
    vertices=[0]; edges=[]; tour=[]
    while vertices:
        i=vertices[-1]
        if out[i]:
            edge=out[i].pop()
            edges.append(edge); vertices.append(edge[1])
        else:
            vertices.pop()
            if edges: tour.append(edges.pop())
    tour.reverse()
    assert len(tour)==len(arcs)
    paths=[]; literal_edges=set(); all_v=set().union(*P)
    for i,slots in enumerate(P):
        paths.append([[('h',i,a,z) for z in range(1+(a%3))]
                      for a in range(len(slots))])
        for path in paths[-1]:
            all_v.update(path)
            literal_edges.update(frozenset((u,v)) for u,v in zip(path,path[1:]))
            literal_edges.update(frozenset((s,u)) for u in path for s in B[i])
    cyc=[]
    for previous,(i,j,s) in zip(tour[-1:]+tour[:-1],tour):
        assert previous[1]==i and s in B[i]
        cyc += [previous[2],*paths[i].pop()]
    assert len(cyc)==len(set(cyc))==len(all_v)>=3 and set(cyc)==all_v
    assert all(frozenset((u,v)) in literal_edges for u,v in zip(cyc,cyc[1:]+cyc[:1]))

def parts(q,p):
    return [set(range(i*p,(i+1)*p)) for i in range(q)]


def star_literal(p0, c, d):
    P=parts(d+1,1)
    P[0]=set(range(d+1,d+1+p0))
    C=set(sorted(P[0])[:c])
    B=[set.union(*P)]+[P[i]|C for i in range(1,d+1)]
    center=[('h',0,a) for a in range(p0)]
    leaves=[('h',i,0) for i in range(1,d+1)]
    vertices=set(center+leaves)|set.union(*P)
    def legal(u,v):
        if isinstance(u,int) and isinstance(v,int): return u!=v
        if isinstance(v,int): u,v=v,u
        return isinstance(u,int) and u in B[v[1]]
    if d<=2*c:
        gaps=[leaves[i:i+2] for i in range(0,d,2)]
        active=sorted(C)[:len(gaps)]; free=iter(sorted(P[0]-set(active)))
        cyc=[]
        for j,u in enumerate(center):
            cyc.append(u)
            if j>=len(gaps): cyc.append(next(free)); continue
            a,*tail=gaps[j]; cyc += [next(iter(P[a[1]])),a,active[j]]
            if tail:
                (b,)=tail;cyc += [b,next(iter(P[b[1]]))]
        assert len(cyc)==len(vertices)==len(set(cyc)) and set(cyc)==vertices
        assert all(legal(u,v) for u,v in zip(cyc,cyc[1:]+cyc[:1]))
    if len(vertices)<=12:
        V=center+leaves+sorted(set.union(*P))
        adj=[[j for j,v in enumerate(V) if legal(u,v)] for u in V]
        states=[set() for _ in range(1<<len(V))];states[1].add(0)
        for m,ends in enumerate(states):
            for i in ends:
                for j in adj[i]:
                    if not m>>j&1: states[m|1<<j].add(j)
        assert bool(states[-1] & set(adj[0]))==(d<=2*c)


def tree_literal(t,T,root,padded=False):
    n=len(T); P=parts(n,t+1)
    B=[P[i].copy() for i in range(n)]
    for i in range(n):
        for j in T[i]: B[i].update(sorted(P[j])[:t])
    paths=[[[('h',i,a,z) for z in range(1+(a%3))] for a in range(len(P[i]))]
           for i in range(n)]
    if padded:
        paths=[[A[0],*([[]]*(len(A)-1))] for A in paths]
    def weave(i,parent):
        cut=None if parent is None else min(P[i]&B[parent])
        children=[j for j in sorted(T[i]) if j!=parent]
        S=sorted(P[i]-{cut}); bins={s:[] for s in S}
        for j in children:
            a=next(s for s in S if s in B[j] and len(bins[s])<2)
            bins[a].append(weave(j,i))
        route=[]
        for path,s in zip(paths[i],S):
            route+=path
            group=bins[s]
            if not group: route.append(s)
            elif len(group)==1:
                (r,a),=group; route += [r,*a,s]
            else:
                (r,a),(w,b)=group; route += [r,*a,s,*b,w]
        if cut is not None: route+=paths[i][-1]
        return cut,route
    _,cyc=weave(root,None)
    all_v=set.union(*P)|{v for W in paths for A in W for v in A}
    edges={frozenset((s,v)) for i in range(n) for s in B[i] for A in paths[i] for v in A}
    edges.update(frozenset((u,v)) for W in paths for A in W for u,v in zip(A,A[1:]))
    sep=set.union(*P)
    assert len(cyc)==len(set(cyc))==len(all_v) and set(cyc)==all_v
    assert all((u in sep and v in sep) or frozenset((u,v)) in edges
               for u,v in zip(cyc,cyc[1:]+cyc[:1]))

def main():
    P=parts(3,2); links=[(i,j) for i in range(3) for j in range(3) if i!=j]
    n=trees=0
    for m in product(range(4),repeat=6):
        B=[s.copy() for s in P]
        for mask,(i,j) in zip(m,links):
            B[i].update(v for b,v in enumerate(sorted(P[j])) if mask>>b&1)
        if reserve(B,P)<2: continue
        arcs,tree=three(B,P); physical(B,P,arcs); n+=1; trees+=tree
    assert n>0 and trees>0
    rng=Random(392); replay=0
    for q in range(2,10):
        t=max(2,q*(q-1)//2)
        P=parts(q,t+2)
        for trial in range(75):
            ring=list(range(q));rng.shuffle(ring);B=[s.copy() for s in P]
            for i,j in zip(ring,ring[1:]+ring[:1]):
                B[i].update(rng.sample(sorted(P[j]),t))
            for i in range(q):
                for j in range(q):
                    if i!=j and rng.random() < 0.38:
                        B[i].update(rng.sample(sorted(P[j]),rng.randint(0,len(P[j]))))
            physical(B,P,augment(B,P,t));replay+=1
    P=parts(4,2)
    B=[P[i]|P[(i+1)%4] for i in range(4)]
    B[1].update(P[0])  # K={0,1} is a legal balanced starting cycle
    assert reserve(B,P)==2
    D=support(B,P,{min(P[0]),min(P[1])})
    K={0,1}
    mixed=[c for n in range(2,5) for c in permutations(range(4),n)
           if set(c)&K and set(c)-K and all(y in D[x] for x,y in zip(c,c[1:]+c[:1]))]
    assert mixed and all(len(set(c)&K)==2 for c in mixed)
    for t in range(2,8):
        P=parts(t+2,t)
        B=[set.union(*P)]+[P[i]|P[0] for i in range(1,t+2)]
        assert reserve(B,P)==t
        incoming=[support(B,P)[i][0] for i in range(1,t+2)]
        assert len(set().union(*map(set,incoming)))==t<len(incoming)
        P=parts(2*t+3,t)
        B=[set.union(*(P[j] for j in (i-1,i,i+1) if 0<=j<len(P))) for i in range(len(P))]
        assert reserve(B,P)>=t
        D=support(B,P); arcs=[]
        for j in range(len(P)):
            used=set()
            for i in (j-1,j+1):
                if 0<=i<len(P):
                    v=next(v for v in D[i][j] if v not in used)
                    used.add(v); arcs.append((i,j,v))
        physical(B,P,arcs)
    ntree=0
    for t in range(2,9):
        for trial in range(60):
            size=3+2*t+trial%9
            T=[[] for _ in range(size)]
            for j in range(1,size):
                i=rng.choice([i for i in range(j) if len(T[i])<(2*t if i==0 else 2*t-1)])
                T[i].append(j); T[j].append(i)
            tree_literal(t,T,0);tree_literal(t,T,0,True);ntree+=2
        T=[list(range(1,2*t+1))]+[[0] for _ in range(2*t)]
        tree_literal(t,T,0);tree_literal(t,T,0,True);ntree+=2
    print(f'{ntree} recursively assembled literal tree-support cycles')
    stars=0
    for p0 in range(1,9):
        for c in range(p0+1):
            for d in range(1,2*c+2):
                star_literal(p0,c,d);stars+=1
    print(f'{stars} exact star instances, literal positive cycles and small exhaustive checks')
    print('6 long path-support Hamilton cycles and 6 sharp star bottlenecks')
    print(f'{n} fully enumerated admissible three-shore interfaces ({trees} bidirected path certificates); {replay} balanced augmentations and literal cycles; one premature-ear failure')

if __name__=='__main__':
    main()
