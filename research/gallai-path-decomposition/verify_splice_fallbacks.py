"""Compare fallback optimization with direct placements on distinct edges."""
from itertools import product
from random import Random

from verify_alternating_spokes import edges_of
from verify_forest_anchors import compatible, options
from verify_pooled_insertions import literal, optimized
from verify_pseudoforests import verify


def fixture():
    s,a,j,b,k,c,l,d,t,p,q,w,u,x,v,y = range(16)
    host = [s,a,j,b,k,c,l,d,t]
    cy1,cy2 = [b,a,w,u,x],[v,w,d,c,y]
    cycles = [cy1,cy2,[p,s,q,t]]
    es = edges_of(host)+[e for row in cycles for e in edges_of(row+row[:1])]
    for a0,b0 in product((a,b),(c,d)):
        assert all(not compatible([a0,b0],o)
                   for o in product(options(host,cy1,a0,x),options(host,cy2,b0,y)))
    parts = [[s,a,b,x],[x,u,w,a,j,b,k,c,l,d,t],
             [y,v],[y,c,d,w,v],[p,s,q],[p,t,q]]
    noun = ["O"]*16
    noun[x]=noun[y]="U"
    verify(noun,es,parts)


def main():
    fixture()
    rng=Random(58315)
    empty=multi=0
    for _ in range(3000):
        comp=[(tuple(rng.choices("UOE",k=rng.randint(2,6))),rng.randrange(2)==1)
              for _ in range(rng.randint(1,4))]
        n=rng.randint(1,6)
        edges=[(c,g) for c,(w,cyc) in enumerate(comp) for g in range(1,len(w)+cyc)]
        choices=[rng.sample(edges,rng.randint(0,min(3,len(edges)))) for _ in range(n)]
        empty+=any(not s for s in choices)
        # A private dummy E--E edge is equivalent to spending one net unit.
        full=comp+[("EE",False)]*n
        inp=[set(s+[(len(comp)+i,1)]) for i,s in enumerate(choices)]
        expected=optimized(full,inp)
        best=None
        for row in product(*[s+[None] for s in choices]):
            used=[x for x in row if x is not None]
            if len(used)!=len(set(used)):
                continue
            cost=literal(comp,used)+n-len(used)
            pair=(cost,len(used))
            if best is None or pair<best:
                best=pair
        assert best[0]==expected
        multi+=best[1]>1
    print(f"3,000 placement comparisons, {empty:,} missing-host cases, "
          f"{multi:,} optima needing multiple splices, and the forced graph")


if __name__=="__main__":
    main()
