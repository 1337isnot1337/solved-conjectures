from flint import fmpz_poly as P,ctx,arb
from itertools import product
ctx.prec=100
for d in range(3,12):
 found=0
 for a in product((-1,0,1),repeat=d-1):
  for b in (-1,1):
   f=P([b,*a,1])
   if f(arb(2).sqrt())*f((arb(5).sqrt()+1)/2)>=0: continue
   if f.factor()[1][0][0].degree()!=d:continue
   roots=[z for z,k in f.complex_roots()]
   for z in roots:
    if not z.imag.is_zero() or not (z.real>arb(2).sqrt() and z.real<(arb(5).sqrt()+1)/2):continue
    best=max((w for w in roots if not w.overlaps(z)),key=lambda w:float(abs(w)))
    if abs(best)>z.real:
     print(f,float(z.real),complex(best),float(abs(best)),flush=True)
     found+=1
  if found>=6:break
 if found:break
