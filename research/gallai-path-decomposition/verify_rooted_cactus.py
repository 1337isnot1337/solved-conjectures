"""Verify rooted cactus insertions and their endpoint shortage increments."""
from itertools import product
from random import Random
from collections import defaultdict

from verify_alternating_spokes import edges_of, shortage
from verify_cycle_chains import glue
from verify_pseudoforests import forest_paths, verify


def attach(path, root, cycles, marks):
    out=defaultdict(list)
    for c in cycles:
        for x,y in zip(c,c[1:]+c[:1]):
            out[x].append(y)
    stack=[root]
    rev=[]
    while stack:
        x=stack[-1]
        if out[x]:
            stack.append(out[x].pop())
        else:
            rev.append(stack.pop())
    tour=rev[::-1]
    assert len(tour)==1+sum(map(len,cycles))
    steps=[0,*[i for i,x in enumerate(tour) if x in marks],len(tour)-1]
    assert len(steps)==len(marks)+2
    ps=[tour[i:j+1] for i,j in zip(steps,steps[1:])]
    i=path.index(root)
    ps[0]=path[:i]+ps[0]
    ps[-1]=ps[-1]+path[i+1:]
    return ps


def main():
    words=0
    for n in range(2,8):
        for w in product("UOE",repeat=n):
            for cyclic in (False,True):
                for k in range(n-1+cyclic):
                    left=w[:k+1]
                    right=w[k+1:]
                    base=shortage(w,cyclic)
                    assert shortage(left+("O",)+right,cyclic)==base
                    assert shortage(left+("U",)+right,cyclic)<=base+2
                    # Adding E to a cycle already meeting U is neutral.
                    if cyclic and "U" in w:
                        assert shortage(left+("E",)+right,cyclic)==base
                    words+=1
    rng=Random(583)
    paths=endpoint=splices=0
    for _ in range(6000):
        root=rng.randrange(3)
        endpoint+=root in (0,2)
        n=3
        cycles=[]
        sides=[]
        for i in range(rng.randint(1,12)):
            at=rng.choice([root,*range(3,n)])
            side=list(range(n,n+rng.randint(2,5)))
            n+=len(side)
            cycles.append([at,*side])
            sides.append(side)
        joint={c[0] for c in cycles}
        marks=set()
        ts=["O"]*n
        for side in sides:
            if any(x in joint for x in side):
                continue
            x,y=side[:2]
            marks.add(x)
            if rng.randrange(2):
                ts[x]=ts[y]="U"
        forest=[]
        for x in (0,2):
            if rng.randrange(2):
                forest.append((x,len(ts)))
                ts.append(rng.choice("UOE"))
        fs,deg=forest_paths(len(ts),forest)
        output,ns=glue(fs,attach([0,1,2],root,cycles,marks),deg)
        graph=edges_of([0,1,2])+[e for c in cycles for e in edges_of(c+[c[0]])]
        graph.extend(frozenset(e) for e in forest)
        verify(ts,graph,output)
        paths+=len(output)
        splices+=ns
    assert endpoint and splices
    print(f"{words:,} word comparisons; 6,000 cacti; {paths:,} paths; "
          f"{endpoint:,} endpoint roots; {splices:,} bridge splices")


if __name__=="__main__":
    main()
