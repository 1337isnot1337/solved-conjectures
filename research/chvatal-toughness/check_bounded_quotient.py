"""Exhaustive deletion, partition and Euler checks on small quotient models."""
from itertools import product, combinations_with_replacement
from random import Random

def parts(v):
    if not v:
        yield ()
        return
    def rec(p):
        if len(p) == len(v):
            yield p
            return
        for i in range(max(p)+2):
            yield from rec(p+(i,))
    yield from rec((0,))

def connected_count(d, masks):
    parent=list(range(d))
    def root(a):
        while a != parent[a]:
            a=parent[a]
        return a
    for a,b in masks:
        parent[root(a)]=root(b)
    return len({root(a) for a in range(d)})

def conditions(d, edges, sizes, t):
    n_good=True
    allv=(1<<d)-1
    for cut in range(1<<d):
        live=[i for i in range(d) if not(cut>>i&1)]
        m=sum(sizes[i] for i in range(d) if cut>>i&1)
        z=sum(all(cut>>i&1 for i in e) for e in edges)
        for p in parts(live):
            ix=dict(zip(live,p))
            h=len(set(p))
            x=sum(len(e)==2 and e[0] in ix and e[1] in ix and ix[e[0]]!=ix[e[1]] for e in edges)
            if h+z>=2 and m+x<t*(h+z):
                n_good=False
                break
        if not n_good: break
    return n_good

def direct(d, edges, sizes, t):
    for cut in range(1<<d):
        live=[i for i in range(d) if not(cut>>i&1)]
        ix={v:k for k,v in enumerate(live)}
        m=sum(sizes[i] for i in range(d) if cut>>i&1)
        filtered=[tuple(ix[v] for v in e if v in ix) for e in edges]
        for dead in range(1<<len(edges)):
            kept=[e for j,e in enumerate(filtered) if not(dead>>j&1)]
            n=connected_count(len(live),[e for e in kept if len(e)==2])+sum(not e for e in kept)
            if n>=2 and m+dead.bit_count()<t*n: return False
    return True

def euler(d, edges, sizes):
    for choices in product(*(tuple(combinations_with_replacement(e,2)) for e in edges)):
        deg=[0]*d
        for i,j in choices:
            deg[i]+=1
            deg[j]+=1
        if all(2<=a<=2*b and not(a%2) for a,b in zip(deg,sizes)) and connected_count(d,choices)==1:
            return True
    return False

def main():
    rng=Random(13071)
    checked=good=0
    for _ in range(360):
        d=rng.randint(2,5)
        t=rng.choice((3,4))
        sizes=tuple(rng.randint(3 if t==3 else 2,18) for i in range(d))
        edges=tuple(tuple(sorted(rng.sample(range(d),rng.choice((1,2,2,2,2))))) for j in range(rng.randint(4,12)))
        f=conditions(d,edges,sizes,t)
        assert f==direct(d,edges,sizes,t),(d,edges,sizes,t)
        if f:
            assert euler(d,edges,sizes),(d,edges,sizes,t)
            good+=1
        checked+=1
    for j in range(72):
        t=rng.choice((3,4))
        d=rng.choice((2,3))
        # Repeated K2 or K3 meets the partition bound; large cliques cover any full clique deletion.
        base=[(0,1)] if d==2 else [(0,1),(1,2),(0,2)]
        edges=tuple(base*(2*t if d==2 else t))
        sizes=tuple(t*(d+len(edges))+rng.randrange(3) for i in range(d))
        assert conditions(d,edges,sizes,t) and direct(d,edges,sizes,t) and euler(d,edges,sizes)
        checked+=1
        good+=1
    print(f"Checked {checked} cut equivalences and {good} Hamiltonian Euler quotients.")

if __name__=="__main__":
    main()
