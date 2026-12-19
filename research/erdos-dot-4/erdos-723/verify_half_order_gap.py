"""Show sharpness of the half-order threshold in AG(2,4) by exact enumeration."""
from itertools import combinations,product
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    from verify_full_order_code import add,mul
n=4
points=list(product(range(n),repeat=2))
inc=[set(i*n+add(y,mul(i,x,2,n),2,n) for i in range(n)) | {n*n+x} for x,y in points]
hyperovals=words=0
seen=set()
for U in combinations(range(n*n),n+2):
    cov=[sum(l in inc[i] for i in U) for l in range(n*(n+1))]
    if set(cov)-{0,2}: continue
    hyperovals+=1
    for S in combinations(U,(n+2)//2):
        S=set(S)
        z=[(1 if i in S else -1) if i in U else 0 for i in range(n*n)]
        f=[sum(z[i] for i in U if l in inc[i])//2 for l in range(n*(n+1))]
        assert all(sum(f[i*n:(i+1)*n])==0 for i in range(n+1))
        assert max(map(abs,f))==1 and sum(v*v for v in f)==n*(n+2)//4
        assert all(sum(f[l] for l in inc[i])==2*z[i] for i in range(n*n))
        assert tuple(f) not in seen
        seen.add(tuple(f))
        words+=1
assert hyperovals>0
print(hyperovals, 'affine hyperovals;',words,'distinct equality words')

# Equality at d=1 for n=3,4,5,7,9: all ordered parallel-line pairs.
for p,n in [(3,3),(2,4),(5,5),(7,7),(3,9)]:
    points=list(product(range(n),repeat=2))
    masks=[set(i*n+add(y,mul(i,x,p,n),p,n) for i in range(n)) | {n*n+x} for x,y in points]
    count=0
    for direction in range(n+1):
        for i,j in product(range(n),repeat=2):
            if i==j: continue
            a=direction*n+i; b=direction*n+j
            z=[int(a in L)-int(b in L) for L in masks]
            cov=[sum(z[k] for k,L in enumerate(masks) if m in L) for m in range(n*(n+1))]
            assert cov[a]==n and cov[b]==-n and sum(map(abs,cov))==2*n
            assert sum(1 for v in z if v==1)==sum(1 for v in z if v==-1)==n
            count+=1
    assert count==(n+1)*n*(n-1)
    print(f'AG(2,{n}), d=1: {count} ordered parallel-line examples at equality')
