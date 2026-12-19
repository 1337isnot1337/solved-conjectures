from itertools import combinations_with_replacement as C
from fractions import Fraction
r=(1.,())
r2=r;r3=r
for m in range(3,14):
 for a in C(range(1,13),m):
  s=sum(a);p=1
  for z in a: p|=p<<z
  d=p.bit_count()/(s+1)
  for x in range(a[-1]+1,s//2+1):
   n=(p&((1<<x)-1)).bit_count()/x
   if n>d:
    r=min(r,(d/n,(n,d,x,a)))
    if x>=2*a[-1]:r2=min(r2,(d/n,(n,d,x,a)))
    if x>=3*a[-1]:r3=min(r3,(d/n,(n,d,x,a)))
 print(m,r,r2,r3,flush=True)
