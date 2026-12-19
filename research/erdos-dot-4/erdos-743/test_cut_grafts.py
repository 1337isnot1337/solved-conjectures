"""Cut-and-graft choices for one-step packing extension."""
from itertools import combinations, product
from test_full_donor_stars import tree, signature, packings, shapes, common_endpoint_paths

def donor_choices(es):
    vs=sorted({v for e in es for v in e})
    ren={v:i for i,v in enumerate(vs)}
    def sig(es):
        return signature(len(vs),[(ren[u],ren[v]) for u,v in es])
    target=sig(es)
    adj={v:[] for v in vs}
    for u,v in es:
        adj[u].append(v)
        adj[v].append(u)
    yield ()
    for root in vs:
        first=tuple((root,v) for v in adj[root])
        def traverse(u,p):
            for v in adj[u]:
                if v!=p:
                    yield (u,v)
                    yield from traverse(v,u)
        tail=tuple((u,v) for u,v in traverse(root,None) if u!=root)
        for d in range(len(tail)+1):
            for extra in combinations(tail,d):
                graft=first+extra
                new=list(set(tail)-set(extra))+[(root,v) for u,v in graft]
                if sig(new)==target: yield graft

def graft_shapes(m,p):
    targets={}
    for selected in product(*(tuple(donor_choices(es)) for es in p)):
        arcs=sum(selected,())
        child={v for u,v in arcs}
        if len(child)!=len(arcs): continue
        es=arcs+tuple((m,v) for v in range(m) if v not in child)
        if tree(es): targets.setdefault(signature(m+1,es),selected)
    return targets

if __name__=='__main__':
    for m in (5,7):
        p=common_endpoint_paths(m)
        wanted=signature(m+1,list(zip(range(m),range(1,m+1))))
        got=graft_shapes(m,p)
        print("shared-endpoint paths m=",m,"P_(m+1) witness:",got.get(wanted))
    for m in range(2,7):
        top=shapes(m+1)
        for count,p in enumerate(packings(m),1):
            missed=set(top)-set(graft_shapes(m,p))
            if missed:
                print("Missed at m=",m,"packing=",p,"upper examples=", [top[s] for s in sorted(missed)])
                break
        else:
            print("m=",m,"packings=",count,"upper shapes=",len(top),"all reachable")
            continue
        break
