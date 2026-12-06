"""Compare cokernel sizes of the restricted affine and projective incidence maps."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
with redirect_stdout(StringIO()):
    from verify_full_order_code import add, mul, image_size

for p,q in [(2,2),(3,3),(2,4),(5,5),(7,7),(3,9)]:
    P=list(product(range(q), repeat=2))
    stars=[[add(y,mul(a,x,p,q),p,q) for a in range(q)]+[x] for x,y in P]
    b=q+1
    aff=[[int(star[i]==j)-int(star[i]==0)
          for i in range(b) for j in range(1,q)] for star in stars[1:]]
    full=[[int(star[i]==j) for i in range(b) for j in range(q)] for star in stars]
    proj=[[int(star[i]==j) for i in range(b) for j in range(q)] for star in stars[1:]]
    proj.extend([[int(i==k)-1 for i in range(b) for j in range(q)] for k in range(b)])
    for d in sorted({p,q}):
        affsize=image_size([[v%d for v in row] for row in aff], p,d)
        projsize=image_size([[v%d for v in row] for row in proj], p,d)
        assert projsize==d**q*affsize
        print(f'n={q}, modulus={d}: projective cokernel is {d}× affine cokernel by cardinality')
        fullsize=image_size([[v%d for v in row] for row in full],p,d)
        proj_cok=d**(q*q+q)//projsize
        full_cok=d**(q*q)//fullsize
        assert proj_cok==d**q*full_cok
        print(f'  full affine comparison: projective cokernel is {d}^{q}× affine cokernel')
