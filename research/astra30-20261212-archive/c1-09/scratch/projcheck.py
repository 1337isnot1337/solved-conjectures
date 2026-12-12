from itertools import combinations, permutations, product
from collections import deque
from collections import Counter
def projection(n):
    masks=range(1,1<<n)
    def ok(a,b):return (a&b).bit_count()!=1
    pool=[(a,b) for a,b in product(masks,repeat=2) if ok(a,b)]
    tests=Counter()
    for a,b in pool:
        assert (a|b).bit_count()>=2
        for f in masks:
            if f.bit_count()>=2 and ok(f,a) and ok(f,b):
                assert ok(f,a|b)
                tests['old']+=1
        for c,d in pool:
            if not ok(a,d) or not ok(b,c):continue
            if (a&c) and (b&d):
                assert ok(a|b,c|d)
                tests['same']+=1
            if ok(a,c) and ok(b,d):
                assert ok(a|b,c|d)
                tests['disjoint']+=1
    return tests
print('Projection with five outside vertices',projection(5),flush=True)
k=6
V=range(k)
M=[(i,i+1) for i in range(0,k,2)]
for m in range(4):
    q=deque([tuple(V)])
    reached=set(q)
    while q:
        state=q.popleft()
        x=state.index(0)
        for y in V:
            if x==y or tuple(sorted((x,y))) in M[:m]:continue
            t=list(state)
            t[x],t[y]=t[y],t[x]
            t=tuple(t)
            if t not in reached:
                reached.add(t);q.append(t)
    print('Missing',m,'reachable states',len(reached))
    assert reached==set(permutations(V))
edges=list(combinations(V,2))
types={(0,i):i-1 for i in range(1,k)}
avail=[set(V) for _ in V]
for (x,y),t in types.items():
    avail[x].remove(t);avail[y].remove(t)
ct=[0]*4
def search():
    if len(types)==len(edges):
        missing=[next(iter(a)) for a in avail]
        for m in range(4):
            hits=0
            for t in V:
                X=set(V)-{v for e,s in types.items() if s==t and e not in M[:m] for v in e}
                P=[(u,v) for u,v in M[:m] if {u,v}<=X]
                L=sorted(X-{v for e in P for v in e})
                assert len(L)%2==0
                P+=list(zip(L[::2],L[1::2]))
                for u,v in P:
                    assert (missing[u]==t)==(missing[v]==t)
                    hits+=int(missing[u]==t)
            assert hits==3
            ct[m]+=1
        return
    x,y=min((e for e in edges if e not in types),key=lambda e:len(avail[e[0]]&avail[e[1]]))
    for t in avail[x]&avail[y]:
        avail[x].remove(t);avail[y].remove(t)
        types[x,y]=t
        search()
        del types[x,y]
        avail[x].add(t);avail[y].add(t)
search()
print('Normalized K6 completions checked by missing matching size',ct)
