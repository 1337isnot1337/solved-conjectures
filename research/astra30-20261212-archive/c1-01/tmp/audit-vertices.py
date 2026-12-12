from fractions import Fraction as F
from itertools import combinations_with_replacement,product
import check_equal as e

# All vertices of (x1,x2,x3,z) come from three independent
# saturated constraints plus the sum constraint. Generate all pins,
# every allowed link and the sum, eliminate variables by row reduction.
def solve(eq):
    A=[list(map(F,row)) for row in eq]
    for j in range(4):
        k=next((i for i in range(j,4) if A[i][j]),None)
        if k is None:return None
        A[k],A[j]=A[j],A[k]
        A[j]=[v/A[j][j] for v in A[j]]
        for i in range(4):
            if i!=j and A[i][j]:
                A[i]=[a-A[i][j]*b for a,b in zip(A[i],A[j])]
    return tuple(r[-1]for r in A)

from functools import lru_cache
@lru_cache(None)
def inverse_templates(linked):
    rows=[[int(i==j)for j in range(4)]for i in range(4)]+[[int(i==j)-int(j==3)for j in range(4)]for i in linked]
    templates=[]
    for ix in combinations_with_replacement(range(len(rows)),3):
        if len(set(ix))<3:continue
        mat=[[1,1,1,0]]+[rows[i]for i in ix]
        inv=[solve([r+[int(i==j)]for i,r in enumerate(mat)])for j in range(4)]
        if inv[0] is not None:
            assert all(c.denominator in [1,2,3] for v in inv for c in v)
            templates.append((ix,[[int(6*c)for c in v]for v in inv]))
    return templates
def exhaustive(bins,s):
    linked=tuple(j for j in range(3)if all(s[i]for i in range(3)if i!=j))
    pts=set()
    for ix,inv in inverse_templates(linked):
        for rhs in product(*(set(bins[i]) if i<4 else (0,)for i in ix)):
            v=tuple(sum(r*inv[j][k]for j,r in enumerate((12,*rhs)))for k in range(4))
            if any(v[j]>v[3]for j in linked):continue
            if any(x<6*a or x>6*b for x,(a,b)in zip(v,bins)):continue
            assert all(x%6==0 for x in v)
            pts.add(tuple(x//6 for x in v))
    for i,(a,b)in enumerate(bins):
        if a==b:continue
        if not any(h[i]>a for h in pts) or not any(h[i]<b for h in pts):return set()
    return pts

for coarse in (True,False):
    bins=[(12,12),(0,12),(0,0)]if coarse else [(12,12),(6,12),(6,6),(0,6),(0,0)]
    n=cnt=0
    for triple in combinations_with_replacement(bins,3):
        for fourth in bins:
            bounds=(*triple,fourth)
            for marks in product(range(2),repeat=3):
                pts=exhaustive(bounds,marks)
                got=set(e.vertices(bounds,marks))
                assert pts==got,(bounds,marks,pts-got,got-pts)
                n+=1;cnt+=len(pts)
    print('coarse',coarse,'patterns',n,'vertices',cnt,flush=True)

