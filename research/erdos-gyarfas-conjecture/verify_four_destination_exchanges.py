#!/usr/bin/env python3
"""Audit weighted four-destination exchanges by direct ears and matchings."""
from collections import Counter
from itertools import combinations, product
from random import Random

PARTITIONS = (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))


def norm_pairing(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


def ears(n, source, adj):
    def walk(l,path,blocks):
        for r in adj[l]:
            if r>=n:
                yield r,blocks,(*path,(l,r))
            elif r not in blocks:
                yield from walk(r,(*path,(l,r)),blocks|{r})

    return list(walk(source,(),set()))


def independent_routes(n, P, Q, extra, adj):
    best, winners = {}, {}
    for pack in product(*(ears(n,p,adj) for p in P)):
        used,dest,chosen=set(),set(),set()
        for q,blocks,path in pack:
            if q in dest or blocks & used:
                break
            dest.add(q); used |= blocks; chosen.update(path)
        else:
            if not dest <= set(Q):
                continue
            key=frozenset(dest)
            val=len(used)+len(P)
            matching=frozenset(chosen|{(i,i) for i in range(n) if i not in used})
            if val<best.get(key,float("inf")):
                best[key]=val; winners[key]={matching}
            elif val==best[key]:
                winners[key].add(matching)
    return best,winners


def matching_opt(n, P, Q, adj):
    L=tuple(range(n))+P
    best,winners=float("inf"),set()
    def rec(i,used,cost,chosen):
        nonlocal best,winners
        if cost>best:
            return
        if i==len(L):
            if cost<best:
                best=cost; winners=set()
            winners.add(frozenset(chosen))
            return
        l=L[i]
        cand=adj[l]+([l] if l<n else [])
        for r in cand:
            if r not in used and (r<n or r in Q):
                rec(i+1,used|{r},cost+(l!=r or l>=n),(*chosen,(l,r)))
    rec(0,set(),0,())
    return best,winners


def physical_paths(A,B,quad,n):
    # Vertex labels retain their bipartition, even for equal block indices.
    adjacency={}
    for l,r in A^B:
        u,v=(0,l),(1,r)
        adjacency.setdefault(u,set()).add(v)
        adjacency.setdefault(v,set()).add(u)
    terminals={(1,v) for v in quad}
    assert {v for v in adjacency if len(adjacency[v])==1}==terminals
    seen=set()
    results=[]
    for st in sorted(terminals):
        if st in seen:
            continue
        path=[st]
        prev=None
        while True:
            step=adjacency[path[-1]]-{prev}
            if not step:
                break
            assert len(step)==1
            prev=path[-1]
            path.append(next(iter(step)))
        assert not set(path)&seen
        seen.update(path)
        assert path[-1] in terminals and all(i<n for _,i in path[1:-1])
        edges=frozenset((a[1],b[1]) if a[0]==0 else (b[1],a[1])
                        for a,b in zip(path,path[1:]))
        results.append((path,edges))
    assert len(results)==2
    return results


def is_cyclic(n, extra):
    G={i:set() for i in range(2*n)}
    for l,r in extra|{(i,i) for i in range(n)}:
        if l<n and r<n:
            G[l].add(r+n); G[r+n].add(l)
    seen=set()
    for v in sorted(G):
        if v in seen:
            continue
        todo=[(v,None)]
        while todo:
            u,p=todo.pop()
            if u in seen:
                return True
            seen.add(u)
            todo.extend((w,u) for w in G[u] if w!=p)
    return False


def verify(n,t,extra,selected,common,quad,cnts):
    adj=[[r for l0,r in sorted(extra) if l==l0] for l in range(n+t)]
    P=tuple(sorted(selected))
    allq=tuple(common)+tuple(quad)
    costs,routings=independent_routes(n,P,allq,extra,adj)
    opts={}
    K=set(common)
    for a,b in combinations(quad,2):
        key=frozenset(K|{a,b})
        c,pack=matching_opt(n,P,key,adj)
        assert c==costs.get(key,float("inf"))
        assert pack==routings.get(key,set())
        opts[frozenset((a,b))]=pack
    actual=tuple(norm_pairing(tuple(tuple(quad[j] for j in p) for p in part))
                 for part in PARTITIONS)
    def cost(tw):
        return costs.get(frozenset(K|set(tw)),float("inf"))
    sums={p:sum(map(cost,p)) for p in actual}
    score=min(sums.values())
    if score==float("inf"):
        return
    minimizers={p for p in sums if sums[p]==score}
    assert len(minimizers)>=2
    cnts["min"+str(len(minimizers))]+=1
    exhibited={}
    for part in sorted(minimizers):
        U,V=part
        for A,B in product(opts[frozenset(U)],opts[frozenset(V)]):
            paths=physical_paths(A,B,quad,n)
            pairing=norm_pairing([(pa[0][1],pa[-1][1]) for pa,_ in paths])
            exhibited.setdefault(pairing,paths[0][1]|paths[1][1])
            active=0
            for pa,C in paths:
                a,b=pa[0][1],pa[-1][1]
                if a not in U:
                    a,b=b,a
                assert a in U and b in V
                assert len(C)%2==0 and len(C)==len(pa)-1
                r=len(C)//2
                U1=(set(U)-{a})|{b}
                V1=(set(V)-{b})|{a}
                part1=norm_pairing((U1,V1))
                assert part1 in minimizers and {part,part1,pairing}==set(actual)
                assert A^C in opts[frozenset(U1)] and B^C in opts[frozenset(V1)]
                x=sum(l==j and l<n for l,j in C&A)
                y=sum(l==j and l<n for l,j in C&B)
                shift=cost(U1)-cost(U)
                assert shift==x-y and r>=1+abs(shift)
                assert x+y<=r-1
                epsilon=(r-1-shift)%2
                active+=r+1+epsilon
                if r>1 and abs(shift)==r-1:
                    cnts["rigid"]+=1
                    assert sorted((x,y))==[0,r-1]
                cnts["flips"]+=1
            assert cost(U)+cost(V)-2*len(P)>=active
    if len(minimizers)==2:
        assert set(exhibited)==set(actual)-minimizers
    else:
        assert len(exhibited)>=2 and is_cyclic(n,extra)
        for A,B in combinations(exhibited.values(),2):
            remainder=A^B
            assert remainder and all(l<n and r<n for l,r in remainder)
            degree=Counter(v for l,r in remainder for v in ((0,l),(1,r)))
            assert all(d%2==0 for d in degree.values())


def main():
    R=Random(640714)
    totals=Counter()
    for n,t in [(3,4),(4,4),(5,4),(6,4),(6,5),(7,5),(8,5),(8,6)]:
        accepted=0
        for trial in range(10000):
            # Use uniform nonmatching stubs, requiring ports to attach outside
            # the core; no parallel edge and no existing matching edge.
            A=[i for i in range(n) for _ in range(2)]
            B=A[:]
            R.shuffle(A); R.shuffle(B)
            ar=set(zip(A[t:],B[t:]))|{(n+i,B[i]) for i in range(t)}|{(A[i],n+i) for i in range(t)}
            if len(ar)!=2*n+t or any(l==r<n for l,r in ar):
                continue
            m=R.randint(2,min(3,t-2))
            P=R.sample(range(n,n+t),m)
            sinks=R.sample(range(n,n+t),m+2)
            verify(n,t,ar,P,sinks[4:],sinks[:4],totals)
            totals["fixtures"]+=1
            accepted+=1
            if accepted==40:
                break
        assert accepted==40
    assert totals["min2"] and totals["min3"] and totals["rigid"]
    print(dict(sorted(totals.items())))
    print("Independent ears/matching optima, physical exchanges, all tie cases, and length constraints passed.")


if __name__=="__main__":
    main()
