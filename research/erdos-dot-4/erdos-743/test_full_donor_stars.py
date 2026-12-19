"""Enumerate possible one-step top shapes under whole-donor-star swaps."""
from itertools import combinations, product

def signature(n, edges, root=None):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def dfs(u,p):
        return '('+''.join(sorted(dfs(v,u) for v in adj[u] if v!=p))+')'
    return dfs(root,-1) if root is not None else min(dfs(v,-1) for v in range(n))

def tree(edges):
    roots = {}
    def find(u):
        while u in roots:
            u=roots[u]
        return u
    for u,v in edges:
        a,b=find(u),find(v)
        if a==b: return False
        roots[a]=b
    return len({v for e in edges for v in e})==len(edges)+1

def shapes(n):
    out={}
    for es in combinations(combinations(range(n),2),n-1):
        if tree(es):
            out.setdefault(signature(n,es),es)
    return out

def packings(m):
    def lower(left,k):
        if k==1:
            yield ()
            return
        for es in combinations(left,k-1):
            if tree(es):
                for rest in lower(left-set(es),k-1):
                    yield (es,)+rest
    clique=set(combinations(range(m),2))
    for top in shapes(m).values():
        for rest in lower(clique-set(top),m-1):
            yield (top,)+rest

def reachable(m,p):
    choices=[]
    for tree_edges in p:
        vs={v for e in tree_edges for v in e}
        choices.append([()]+[tuple((u,b if a==u else a) for a,b in tree_edges if u in (a,b)) for u in vs])
    out=set()
    for selected in product(*choices):
        arcs=sum(selected,())
        child={v for u,v in arcs}
        if len(child)!=len(arcs): continue
        es=arcs+tuple((m,v) for v in range(m) if v not in child)
        if tree(es): out.add(signature(m+1,es))
    return out

if __name__ == '__main__':
    for m in range(2,7):
        top=shapes(m+1)
        for count,p in enumerate(packings(m),1):
            missed=set(top)-reachable(m,p)
            if missed:
                print("Missed at m=",m,"packing=",p,"upper examples=", [top[s] for s in sorted(missed)])
                break
        else:
            print("m=",m,"packings=",count,"upper shapes=",len(top),"all reachable")
            continue
        break

def common_endpoint_paths(m):
    assert m%2==1
    k=(m-1)//2
    inf=2*k
    out={}
    for j in range(k):
        offsets=[0]+[s*d for d in range(1,k) for s in (-1,1)]+[-k]
        cyc=[inf]+[(j+d)%(2*k) for d in offsets]+[inf]
        at=cyc.index(0)
        for p in (cyc[:at+1],cyc[at:]):
            assert len(set(p))==len(p) and {p[0],p[-1]}=={0,inf}
            assert len(p) not in out
            out[len(p)]=tuple(tuple(sorted(e)) for e in zip(p,p[1:]))
    assert set(out)==set(range(2,m+1))
    edges=[e for es in out.values() for e in es]
    assert sorted(edges)==list(combinations(range(m),2))
    return tuple(out[i] for i in range(m,1,-1))

if __name__=='__main__':
    for m in range(5,102,2):
        p=common_endpoint_paths(m)
        for es in p:
            deg={v:sum(v in e for e in es) for v in {x for e in es for x in e}}
            assert {v for v,d in deg.items() if d==1}=={0,m-1}
        assert m-2>2
    for m in (5,7):
        p=common_endpoint_paths(m)
        assert signature(m+1,list(zip(range(m),range(1,m+1)))) not in reachable(m,p)
    print("49 odd orders 5..101: explicit path decomposition and two-parent obstruction verified")
    print("Orders 5 and 7: independently enumerated all whole-donor-star exchanges")
