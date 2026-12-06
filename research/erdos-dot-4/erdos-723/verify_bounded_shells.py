"""Check mixed-saturation rectangle counts using exact incidence at five orders."""
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, product
from math import comb

with redirect_stdout(StringIO()):
    from verify_full_order_code import add, mul

for p,n in [(3,3),(2,4),(5,5),(7,7),(3,9)]:
    b=n+1
    P=list(product(range(n),repeat=2))
    I={pt: frozenset(i*n+add(pt[1],mul(i,pt[0],p,n),p,n) for i in range(n)) | {n*n+pt[0]} for pt in P}
    x,y=(0,0),(1,0)
    L,=I[x]&I[y]
    Q=[pt for pt in P if L not in I[pt]]
    rowcol={pt:(next(iter(I[x]&I[pt])),next(iter(I[y]&I[pt]))) for pt in Q}
    pairs=defaultdict(list)
    for a,c in combinations(Q,2):
        i,j=rowcol[a]; k,l=rowcol[c]
        pairs[(min(i,k),max(i,k),min(j,l),max(j,l))].append((a,c))
    words=[(S,T) for group in pairs.values() for S,T in product(group,repeat=2) if not (set(S)&set(T))]
    assert len(words)==2*comb(n,2)*comb(n-2,2)
    for S,T in words:
        for B in range(2,n):
            f=[0]*(n*b)
            for pt,z in [(x,B),(y,-B),*((u,1) for u in S),*((u,-1) for u in T)]:
                for ell in I[pt]:f[ell]+=z
            assert max(map(abs,f))==B
            assert sum(v*v for v in f)==n*(2*B*B+4)
    if n==3:
        # All potential unsaturated off-axis weights. The one remaining
        # affine point of L has coefficient zero by the sum condition.
        for zz in product((-1,0,1),repeat=len(Q)):
            if not any(zz):continue
            f=[0]*(n*b)
            for pt,z in [(x,2),(y,-2),*zip(Q,zz)]:
                for ell in I[pt]:f[ell]+=z
            assert max(map(abs,f))>2
    print(f'AG(2,{n}), fixed ordered saturation pair: {len(words)} minimum mixed noncollinear words; all B=2,...,{n-1} checked')
