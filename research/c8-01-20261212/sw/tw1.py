from itertools import product
from fractions import Fraction as Q
for e,t,ax,bx,ay,by in product(range(2),repeat=6):
 for w in (1,-1):
  if (ax,bx)<(ay,by):continue
  for l in range(-5,6):
   if l in (-1,0): continue
   d=l*(l-1)-4*e
   if not d:
    continue
   a=Q((l-1)*(ax+w*ay)+2*e*(bx+w*by),d)
   b=Q(l*(bx+w*by)+2*e*(ax+w*ay),d)
   if l!=2*(ax*a+bx*b)+w*t or w*l!=2*(ay*a+by*b)+t:continue
   # allowed type of external vertex
   ext=[r for r in product(range(2),repeat=4) if sum(r) and 2*(r[0]*a+r[1]*b)+r[2]+w*r[3]==0]
   if (ax,bx)==(ay,by) and not any(z[2]!=z[3] for z in ext): continue
   print('mode',w,'lambda',l,'adj',e,t,ax,bx,ay,by,'pq',a,b,'ext',ext)
