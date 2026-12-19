"""Test unrestricted assignments of spent spokes to fixed path donors."""
from functools import cache
from itertools import permutations, product
from test_full_donor_stars import common_endpoint_paths, signature, tree

def edge(u,v): return (min(u,v), max(u,v))

def find(m, p):
    @cache
    def choices(t, cuts, spent):
        if not cuts: return (0,)
        if len(cuts)>2: return ()
        vertices={v for e in p[t] for v in e}
        adj={v:set() for v in vertices}
        for u,v in set(p[t])-set(cuts):
            adj[u].add(v)
            adj[v].add(u)
        comps=[]
        while vertices:
            seen=set()
            def go(u):
                if u not in seen:
                    seen.add(u)
                    for v in adj[u]: go(v)
            go(next(iter(vertices)))
            vertices-=seen
            comps.append(seen)
        masks=set()
        for i,c in enumerate(comps):
            if len(c)!=1: continue
            avail=[[1<<v for v in s if spent & (1<<v) and len(adj[v])<=1]
                   for j,s in enumerate(comps) if j!=i]
            masks.update(sum(a) for a in product(*avail))
        return tuple(sorted(masks))
    for order in permutations(range(m)):
        for at in range(m//2+1):  # reversal puts x no later than the midpoint
            chain=order[:at]+(m,)+order[at:]
            if at==m-at and chain[0]>chain[-1]: continue
            used=set()
            top=set()
            for u,v in zip(chain,chain[1:]):
                if v==m: used.add(u)
                elif u==m: used.add(v)
                else: top.add(edge(u,v))
            spent=((1<<m)-1)^sum(1<<v for v in used)
            sets=[choices(t,tuple(sorted(top & set(es))),spent) for t,es in enumerate(p)]
            if not all(sets): continue
            def allocate(t, rem):
                if t==len(sets): return () if rem==0 else None
                for mask in sets[t]:
                    if mask & rem==mask:
                        tail=allocate(t+1,rem^mask)
                        if tail is not None: return (mask,)+tail
                return None
            ans=allocate(0,spent)
            if ans is not None:
                return chain,[[v for v in range(m) if mask & (1<<v)] for mask in ans]
    return None

def verify(m,p,ans):
    chain, grafts=ans
    assert sorted(chain)==list(range(m+1))
    top={edge(u,v) for u,v in zip(chain,chain[1:])}
    final=[top]
    for es,vs in zip(p,grafts,strict=True):
        new=(set(es)-top)|{edge(m,v) for v in vs}
        assert len(new)==len(es) and tree(new)
        def local_sig(es):
            idx={v:i for i,v in enumerate(sorted({v for e in es for v in e}))}
            return signature(len(idx),[(idx[u],idx[v]) for u,v in es])
        assert local_sig(new)==local_sig(es)
        final.append(new)
    assert sum(map(len, final))==(m+1)*m//2
    assert len(set.union(*final))==(m+1)*m//2

if __name__=='__main__':
    for m in (5,7,9):
        p=common_endpoint_paths(m)
        ans=find(m,p)
        verify(m,p,ans)
        print("m=",m,"verified top path and per-color graft vertices:",ans,flush=True)
