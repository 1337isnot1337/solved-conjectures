"""Exact cardinality checks for projected affine star generators over Z/q."""
from itertools import product

def mul(a,b,p,q):
    if q==p: return a*b%p
    a,x=a%p,a//p
    b,y=b%p,b//p
    # t²=t+1 in characteristic 2, t²=-1 in characteristic 3.
    return (a*b+(1 if p==2 else -1)*x*y)%p+p*((a*y+x*b+(x*y if p==2 else 0))%p)

def add(a,b,p,q):
    return (a+b)%p if p==q else (a%p+b%p)%p+p*((a//p+b//p)%p)

def image_size(mat,p,q):
    """Eliminate over Z/p^a using a pivot of smallest p-valuation."""
    B=[row[:] for row in mat]
    ans=1
    while B and B[0]:
        candidates=[(d,i,j) for i,row in enumerate(B) for j,v in enumerate(row)
                    if v for d in [1 if v%p else p]]
        if not candidates: break
        d,i,j=min(candidates)
        B[0],B[i]=B[i],B[0]
        for row in B: row[0],row[j]=row[j],row[0]
        divisor=p if B[0][0]%p==0 else 1
        assert all(v%divisor==0 for row in B for v in row)
        m=q//divisor
        u=pow(B[0][0]//divisor,-1,m)
        ans*=m
        B=[[(v-((row[0]//divisor*u)%m)*w)%q for v,w in zip(row[1:],B[0][1:])]
           for row in B[1:]]
    return ans

for p,q in [(2,2),(3,3),(2,4),(5,5),(7,7),(3,9)]:
    pts=list(product(range(q),repeat=2))
    stars=[[add(y,mul(a,x,p,q),p,q) for a in range(q)]+[x] for x,y in pts]
    assert all(sum(a==b for a,b in zip(s,t))==1 for i,s in enumerate(stars) for t in stars[:i])
    # Set baseline index 0 to zero by subtracting its block constant;
    # the remaining coordinates sum to zero, so drop index q-1.
    rows=[[(int(star[i]==j)+int(star[i]!=0))%q for star in stars[1:]]
          for i in range(q+1) for j in range(1,q-1)]
    size=image_size(rows,p,q)
    assert size==q**((q+1)*(q-2)//2)
    print(f"AG(2,{q}): |L|={q}^({(q+1)*(q-2)//2}), the self-dual size")
