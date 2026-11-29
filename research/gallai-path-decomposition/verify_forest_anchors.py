"""Verify joint forest anchors and local arc-compatibility tests."""
from collections import Counter
from itertools import product
from random import Random

from verify_alternating_spokes import edges_of
from verify_pseudoforests import arcs, verify
from verify_pooled_insertions import optimized


def options(host, cycle, anchor, mark):
    i = host.index(anchor)
    a,b = arcs(cycle,anchor,mark)
    return [(l,r) for l,r in ((a,b),(b,a))
            if set(l[1:]).isdisjoint(host[:i])
            and set(r[1:]).isdisjoint(host[i+1:])]


def outputs(host, anchors, chosen):
    cuts = [host.index(a) for a in anchors]
    pieces = [host[:cuts[0]+1]+chosen[0][0][1:]]
    for i in range(len(cuts)-1):
        pieces.append(chosen[i][1][::-1]+host[cuts[i]+1:cuts[i+1]+1]
                      +chosen[i+1][0][1:])
    pieces.append(chosen[-1][1][::-1]+host[cuts[-1]+1:])
    return pieces


def compatible(anchors, chosen):
    for i in range(len(chosen)-1):
        common = set(chosen[i][1]) & set(chosen[i+1][0])
        if anchors[i]==anchors[i+1]:
            common.discard(anchors[i])
        if common:
            return False
    return True


def monte_carlo():
    rng=Random(58313)
    cases=overlap=0
    for _ in range(3200):
        host=list(range(7))
        k=rng.randint(2,5)
        anchors=sorted(rng.choices(host[1:-1],k=k))
        cs=[]
        # Unique marks, edge-disjoint cycles, common external vertices allowed.
        used=set(edges_of(host))
        for j,a in enumerate(anchors):
            for _ in range(50):
                u,v,w,z=rng.sample(range(8,24),4)
                c=[a,u,v,24+j,w,z]
                ce=set(edges_of(c+c[:1]))
                if not ce.intersection(used):
                    used.update(ce)
                    cs.append(c)
                    break
        assert len(cs)==k
        for chosen in product(*(options(host,c,a,24+j)
                                for j,(c,a) in enumerate(zip(cs,anchors)))):
            p=outputs(host,anchors,chosen)
            good=all(len(q)==len(set(q)) for q in p)
            assert good==compatible(anchors,chosen)
            assert Counter(e for path in p for e in edges_of(path))==Counter(used)
            cases+=1
            overlap+=not good
    return cases,overlap


def forest_check():
    rng=Random(58314)
    count=0
    for _ in range(2000):
        host=list(range(8))
        anchors=sorted(rng.choices(host,k=rng.randint(2,12)))
        cycles=[]
        types=list("O"*len(host))
        for a in anchors:
            x=len(types)
            b,c=x+1,x+2
            types.extend("UOO")
            cycles.append([a,b,c,x])
        chosen=[rng.choice(options(host,c,a,c[-1])) for a,c in zip(anchors,cycles)]
        p=outputs(host,anchors,chosen)
        assert compatible(anchors,chosen)
        assert all(len(q)==len(set(q)) for q in p)
        expect=edges_of(host)+[e for c in cycles for e in edges_of(c+c[:1])]
        assert Counter(e for q in p for e in edges_of(q))==Counter(expect)
        count+=len(cycles)
    return count


def main():
    h=[0,1,2]
    cs=[[1,3,4,5],[1,6,7,8]]
    chosen=[options(h,c,1,c[-1])[0] for c in cs]
    paths=outputs(h,[1,1],chosen)+[[9,0,10],[9,12,2,11,10]]
    # Actual input: a theta with two pending one-interior cycles at vertex 1.
    graph=edges_of(h)+edges_of([0,9,12,2,11,10,0])
    graph += [e for c in cs for e in edges_of(c+c[:1])]
    assert len(set(graph))==len(graph)
    ts=["O"]*13
    ts[5]=ts[8]="U"
    verify(ts,graph,paths)
    assert optimized([("OO",False),("OO",True)],[{(0,1)}]*2)==0
    h=[0,1,2,3]
    a,b=[1,4,5,8,6,7],[2,4,6,9,5,7]
    assert all(not compatible([1,2],o)
               for o in product(options(h,a,1,8),options(h,b,2,9)))
    print("Arc orientation comparisons and conflicts:",monte_carlo())
    print("2,000 forest batches covering",forest_check(),"cycles")


if __name__=="__main__":
    main()
