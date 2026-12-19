"""Exhaust normalized noncollinear balanced signed sets in small Desarguesian planes."""
from itertools import combinations,product
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    from verify_full_order_code import add,mul

for p,n in [(2,2),(3,3),(2,4),(5,5),(7,7)]:
    points=list(product(range(n),repeat=2))
    L=[frozenset(i*n+add(y,mul(a,x,p,n),p,n) for i,a in enumerate(range(n))) | {n*n+x} for x,y in points]
    A={0,n,1}  # Every noncollinear positive triple is affine-equivalent to this.
    for r in ((3,4,5) if n<=5 else (3,4)):
        witnessed=None; tried=0
        for extra in combinations(sorted(set(range(n*n))-A),r-3):
            S=sorted(A|set(extra))
            pos=[sum(i in L[s] for s in S) for i in range(n*(n+1))]
            needs=[(i,c-1) for i,c in enumerate(pos) if c>=2]
            for T in combinations(sorted(set(range(n*n))-set(S)),r):
                tried+=1
                if any(sum(i in L[s] for s in T)<k for i,k in needs):continue
                neg=[sum(i in L[s] for s in T) for i in range(n*(n+1))]
                if max(abs(a-b) for a,b in zip(pos,neg))<=1:
                    witnessed=([points[i] for i in S],[points[i] for i in T]);break
            if witnessed: break
        print(n,r,tried,witnessed,flush=True)
        assert witnessed is None
