"""Find extension witnesses with arbitrary top shape and fixed path donors."""
from itertools import permutations
from functools import cache
from test_full_donor_stars import signature, common_endpoint_paths
from test_unmatched_path import edge

@cache
def shape_reps(n):
    if n==2: return [((0,1),)]
    out={}
    for es in shape_reps(n-1):
        for u in range(n-1):
            plus=es+((u,n-1),)
            out.setdefault(signature(n,plus),plus)
    return list(out.values())

def witness(m,p,shape,root_roles=None,limit=None):
    colors={e:i for i,es in enumerate(p) for e in es}
    @cache
    def components(t,F):
        es=p[t]
        adj={v:set() for e in es for v in e}
        for u,v in set(es)-set(F):
            adj[u].add(v); adj[v].add(u)
        todo=set(adj); ret=[]
        while todo:
            start=min(todo)
            seen={start}; stack=[start]
            while stack:
                u=stack.pop()
                for v in adj[u]-seen:
                    seen.add(v); stack.append(v)
            todo-=seen
            ret.append(({v for v in seen if len(adj[v])<=1},len(seen)==1))
        return ret
    roots={}
    for root in (range(m+1) if root_roles is None else root_roles):
        roots.setdefault(signature(m+1,shape,root),root)
    attempts=0
    for root in roots.values():
        old=tuple(u for u in range(m+1) if u!=root)
        for perm in permutations(range(m)):
            attempts+=1
            if limit is not None and attempts>limit: return None
            mp=dict(zip(old,perm)); mp[root]=m
            cut=[[] for _ in p]
            spent=set(range(m))
            for u,v in shape:
                a,b=edge(mp[u],mp[v])
                if b==m:
                    spent.remove(a)
                else:
                    cut[colors[a,b]].append((a,b))
            if any(len(F)>2 for F in cut): continue
            adj=[]; owners=[]
            for t,F in enumerate(cut):
                if not F: continue
                for ends,singleton in components(t,tuple(sorted(F))):
                    row=sorted((ends & spent) | ({m+t} if singleton else set()))
                    if not row: break
                    adj.append(row); owners.append(t)
                else: continue
                break
            else:
                match={}
                def augment(a,seen):
                    for b in adj[a]:
                        if b in seen: continue
                        seen.add(b)
                        if b not in match or augment(match[b],seen):
                            match[b]=a
                            return True
                    return False
                if all(augment(a,set()) for a in sorted(range(len(adj)),key=lambda a:len(adj[a]))):
                    return tuple(edge(mp[u],mp[v]) for u,v in shape),                            tuple(tuple(sorted(b for b,a in match.items() if b<m and owners[a]==t)) for t in range(len(p)))
    return None

def verify(m,p,ans):
    top,graft=ans
    all_edges=set(top)
    for es,vs in zip(p,graft,strict=True):
        out=(set(es)-set(top))|{edge(m,v) for v in vs}
        assert len(out)==len(es) and not all_edges & out
        all_edges.update(out)
        vertices=sorted({v for e in out for v in e})
        assert len(vertices)==len(es)+1
        # Test connectivity and degrees without assumptions from the matcher.
        adj={v:set() for v in vertices}
        for u,v in out: adj[u].add(v); adj[v].add(u)
        todo={vertices[0]}; seen=set()
        while todo:
            u=todo.pop(); seen.add(u); todo.update(adj[u]-seen)
        assert seen==set(vertices) and max(map(len,adj.values()))<=2
    assert len(all_edges)==m*(m+1)//2


def spider(m,r):
    assert 2*r<=m
    return tuple((0,1+i) for i in range(r))+tuple((1+i,1+r+i) for i in range(r))+tuple((0,v) for v in range(2*r+1,m+1))

if __name__=='__main__':
    m=9; p=common_endpoint_paths(m); s=spider(m,4)
    ans=witness(m,p,s,root_roles=(0,),limit=100_000)
    print("m=9,r=4, x pinned at center: witness",ans)
    if ans is not None: verify(m,p,ans)
    for m in (11,13):
        p=common_endpoint_paths(m); s=spider(m,5)
        # `1` is a leg-internal vertex, while `6` is a terminal leaf.
        for role in (1,6):
            ans=witness(m,p,s,root_roles=(role,),limit=100_000)
            if ans is not None:
                assert signature(m+1,ans[0],m)==signature(m+1,s,role)
                verify(m,p,ans)
            print("m=",m,"r=5, role=",role,"verified witness:",ans)
