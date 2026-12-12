from itertools import product
from functools import cache
from collections import Counter
from math import comb
def rest(n,m=2):
 if n==0:yield ()
 for k in range(m,n+1):
  for p in rest(n-k,k):yield (k,*p)
@cache
def part(n):return [(x,*q)for x in range(2,n+1)for q in rest(n-x)]
@cache
def orbit(k,a,b):
 # order k rotations by 2s, plus k reflections
 n=2*k
 def rate(d):
  if a%d or b%d:return 0
  return comb(n//d,a//d)*comb((n-a)//d,b//d)
 from math import gcd
 return (k*rate(2)+sum(rate(k//gcd(k,j))for j in range(k)))//n
@cache
def gen(k,d,a,b):
 v=[(i,j,orbit(k,i,j))for i,j in product(range(a+1),range(b+1))if i+j>0 and i+j<=2*k]
 q={(0,0,0):1}
 for x,y,w in v:
  if not w:continue
  r=q.copy()
  for (i,j,z),g in q.items():
   for h in range(1,min(d-z,(a-i)//x if x else d,(b-j)//y if y else d)+1):r[i+h*x,j+h*y,z+h]=r.get((i+h*x,j+h*y,z+h),0)+g*comb(h+w-1,h)
  q=r
 return sum(g for (i,j,z),g in q.items()if i==a and j==b)
@cache
def total(typ,a,b):
 if len(typ)==1 and a+b>2*typ[0]-1:return 0
 if len(typ)==1:return comb(2*typ[0]-1,a)*comb(2*typ[0]-1-a,b)
 v=typ[-1];r=typ[1:].count(v)
 return sum(total(typ[:-r],a-i,b-j)*gen(v,r,i,j)for i,j in product(range(a+1),range(b+1)))
if __name__=='__main__':
 types=part(20)
 print('types',len(types),'single',sum(total(x,3,0)for x in types),'double',sum(total(x,3,3)for x in types))
 for j in range(10):
  v=[x for x in types if x[1:].count(2)==j]
  print(j,len(v),sum(total(x,3,0)for x in v),sum(total(x,3,3)for x in v),max((total(x,3,3)for x in v),default=0))

