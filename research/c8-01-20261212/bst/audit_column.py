from math import comb,prod
from functools import cache
from check import partitions
@cache
def restricted(p,c):
 n=sum(p)
 if n==c:return int(p==(1,)*c)
 return sum(restricted((p[:i]+(x-1,)+p[i+1:]) if x>1 else p[:-1],c) for i,x in enumerate(p) if i+1==len(p) or x>p[i+1])
seen=0
for n in range(1,25):
 for p in partitions(n,n):
  a=[1]+[0]*n
  for x in reversed(p):
   for c in range(n,0,-1):a[c]+=(x+c-1)*a[c-1]
  f=restricted(p,0);q=1
  for c in range(n+1):
   if c:q*=n-c+1
   r=restricted(p,c)
   assert q*r==f*a[c]
   h=max(p[0],len(p))
   if c<=h: assert q*r*h**c<=f*comb(h,c)*prod(n+i*h for i in range(c))
   seen+=1
print(seen,'shifted column comparisons')
import stronger as e
e.EXACT=e.LIMIT=180
e.main()
