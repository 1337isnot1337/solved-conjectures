"""Check greedy one-contact reconstruction and the multi-contact boundary."""
from collections import Counter
from itertools import product
from random import Random

from verify_alternating_spokes import edges_of
from verify_forest_anchors import compatible, options, outputs
from verify_pooled_insertions import optimized
from verify_pseudoforests import verify


def greedy(host, records):
    rows = []
    for cycle, anchor, mark, mode in records:
        row = options(host, cycle, anchor, mark)
        if mode:
            # The short arc at an endpoint must face inside the host.
            side = 1 if mode == -1 else 0
            row = [o for o in row if len(o[side]) == 2]
        rows.append((host.index(anchor), mode, anchor, row))
    rows.sort(key=lambda item: item[:2])
    chosen, anchors = [], []
    for _, _, anchor, row in rows:
        arc = next(o for o in row if not chosen or
                   compatible([anchors[-1],anchor],[chosen[-1],o]))
        chosen.append(arc)
        anchors.append(anchor)
    return outputs(host,anchors,chosen)


def check(host, records):
    paths = greedy(host,records)
    assert all(len(p)==len(set(p)) for p in paths)
    expected = edges_of(host)+[e for c,_,_,_ in records for e in edges_of(c+c[:1])]
    assert max(Counter(expected).values())==1
    assert Counter(e for p in paths for e in edges_of(p))==Counter(expected)
    return paths


def fixtures():
    host = [0,1,4,2,3]
    records = [([1,5,6,7],1,7,0),([2,8,6,9],2,9,0)]
    p=check(host,records)+[[10,0,11],[10,12,3,13,11]]
    graph=edges_of(host)+edges_of([0,10,12,3,13,11,0])
    graph += [e for c,_,_,_ in records for e in edges_of(c+c[:1])]
    ts=list("O"*14)
    ts[7]=ts[9]="U"
    assert optimized([("OO",False),("OO",True)],[{(0,1)}]*2)==0
    verify(ts,graph,p)

    host=[0,10,1,11,2,12,3]
    c,d=[1,0,4,5,6],[7,4,3,2,8]
    for a,b in product((0,1),(2,3)):
        rows=list(product(options(host,c,a,6),options(host,d,b,8)))
        assert rows and all(not compatible([a,b],row) for row in rows)


def main():
    fixtures()
    rng=Random(58314)
    count=ties=0
    for _ in range(3000):
        k=rng.randint(3,10)
        host=list(range(k))
        next_v=k+1
        records=[]
        # The direct edges of these cycles form a forest: each used anchor
        # attaches to hub k once, with further cycles hanging from that anchor.
        anchored=set()
        for _ in range(rng.randint(2,12)):
            a=rng.choice(host)
            u,v,x=range(next_v,next_v+3)
            next_v+=3
            c=[a,u,k,x] if a not in anchored else [a,u,v,x]
            anchored.add(a)
            records.append((c,a,x,0))
        # Old endpoint choices may have multiple host contacts and repeat.
        for a,b,mode in [(0,1,-1),(k-1,k-2,1)]:
            for _ in range(rng.randrange(3)):
                x,y=next_v,next_v+1
                next_v+=2
                records.append(([a,y,b,x],a,x,mode))
        rng.shuffle(records)
        check(host,records)
        count+=len(records)
        ties+=len(records)-len({a for _,a,_,_ in records})
    print(f"3,000 batches, {count:,} marks and {ties:,} tied-anchor adjacencies")


if __name__=="__main__":
    main()
