#!/usr/bin/env python3
"""Complete finite wrap certificate for seven-edge short-block overlap."""
from collections import Counter


def scaffold(n, starts, s, x, y):
    """Compressed graph with an explicit, disjoint physical edge expansion."""
    adj = [[] for _ in range(n+2)]
    paths = {}
    fresh = n+2

    def add(a, b, w):
        nonlocal fresh
        assert a != b and (a,b) not in paths
        adj[a].append((b,w))
        adj[b].append((a,w))
        p = [a,*range(fresh,fresh+w-1),b]
        fresh += w-1
        paths[a,b], paths[b,a] = p, p[::-1]

    for j in range(n): add(j,(j+1)%n,1)
    for j in starts:
        if j!=s: add(j,(j+3)%n,3)
    add(s,n,1)
    add(n,n+1,1)
    add(n+1,(s+3)%n,1)
    add(x,n,3)
    add(y,n+1,3)
    edges={frozenset(e) for p in paths.values() for e in zip(p,p[1:])}
    degree=Counter(v for e in edges for v in e)
    assert max(degree.values())<=3
    return adj, paths, edges, fresh


def witness(adj, fresh, a, b):
    """Find a simple dyadic weighted cycle that uses the new edge a--b."""
    targets={1<<i for i in range(2,fresh.bit_length())}
    def visit(q, used, length):
        v=q[-1]
        if v==b: return q if length in targets else None
        if length>=max(targets): return None
        for w,c in adj[v]:
            if used>>w&1 or (len(q)==1 and w==b): continue
            p=visit(q+[w], used|(1<<w),length+c)
            if p is not None: return p
        return None
    p=visit([a],1<<a,3)
    return p+[a] if p is not None else None


def verify(n,k,g,s,x,y,starts):
    adj, expansions, edges, fresh=scaffold(n,starts,s,x,y)
    support=witness(adj,fresh,x,n) or witness(adj,fresh,y,n+1)
    assert support is not None,(n,k,g,s,x,y)
    physical=[support[0]]
    for a,b in zip(support,support[1:]): physical.extend(expansions[a,b][1:])
    size=len(physical)-1
    assert physical[0]==physical[-1]
    assert len(set(physical[:-1]))==size and not size&(size-1)
    assert all(frozenset(p) in edges for p in zip(physical,physical[1:]))
    return size


def disjoint_fixture(n, starts, x, y):
    """Replay a seven-ear with a separate interior; witness uses that ear."""
    adj=[[] for _ in range(n)]
    expansion={}
    fresh=n
    def add(a,b,w):
        nonlocal fresh
        assert (a,b) not in expansion
        vertices=[a,*range(fresh,fresh+w-1),b]
        fresh+=w-1
        expansion[a,b]=vertices
        expansion[b,a]=vertices[::-1]
        adj[a].append((b,w))
        adj[b].append((a,w))
    for z in range(n): add(z,(z+1)%n,1)
    for z in starts: add(z,(z+3)%n,3)
    add(x,y,7)
    targets={1<<i for i in range(2,fresh.bit_length())}
    def visit(q,used,length):
        if q[-1]==y: return q if length in targets else None
        if length>=max(targets): return None
        for z,w in adj[q[-1]]:
            if used>>z&1 or (q[-1]==x and z==y):continue
            p=visit(q+[z],used|1<<z,length+w)
            if p is not None:return p
        return None
    p=visit([x],1<<x,7)
    assert p is not None,(n,starts,x,y)
    p.append(x)
    physical=[x]
    for a,b in zip(p,p[1:]):physical.extend(expansion[a,b][1:])
    assert physical[0]==physical[-1] and len(set(physical[:-1]))==len(physical)-1
    return len(physical)-1


def main():
    counts, wraps, spectrum, disjoint = Counter(), Counter(), Counter(), Counter()
    for n, m in [(12,3),(20,7)]:
        for k in range(1,m):
            for g in range(3):
                start=2*k+2+g
                starts=(list(range(0,2*k,2))+
                        list(range(start,start+2*(m-k),2)))
                free=({1,2*k,start+1,start+2*(m-k)} |
                      set(range(2*k+2,start)) | set(range(n-(2-g),n)))
                assert len(free)==6
                for x in sorted(free):
                    for y in sorted(free):
                        if x<y and (y-x)%n in {z%n for z in (-7,-3,3,7)}:
                            disjoint[disjoint_fixture(n,starts,x,y)]+=1
                for s in starts:
                    for dx in (-2,2,4,8):
                        for dy in (-5,-1,1,5):
                            x,y=(s+dx)%n,(s+dy)%n
                            if x not in free or y not in free: continue
                            if (x-y)%n not in {z%n for z in (-7,-3,3,7)}: continue
                            if abs(dx-dy) not in (3,7): wraps[n]+=1
                            spectrum[verify(n,k,g,s,x,y,starts)]+=1
                            counts[n]+=1
    assert counts=={12:94,20:128} and wraps=={12:30,20:20}
    print(f"{sum(disjoint.values())} disjoint-ear controls: {dict(sorted(disjoint.items()))}.")
    print(f"{sum(counts.values())} physical certificates: {dict(sorted(counts.items()))}; "
          f"true modular wraps {dict(sorted(wraps.items()))}; "
          f"witness lengths {dict(sorted(spectrum.items()))}.")


if __name__ == "__main__":
    main()
