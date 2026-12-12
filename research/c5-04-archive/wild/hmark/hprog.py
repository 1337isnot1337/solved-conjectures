from itertools import combinations,product
from functools import cache
from math import comb,prod,factorial as fac
from collections import Counter
import numpy as np
class Cases:
 def __init__(self,base=8,len4=4,n=39):
  self.base=base;self.L=len4;self.n=n;self.num=(n+1-base)//len4
  assert self.num*len4+base==n+1
  self.root=(1<<base)-1;self.mask=(1<<len4)-1
  self.orbits=[]
  for a in range(1<<len4):
   for b in range(1<<len4):
    if a.bit_count()>3 or b.bit_count()>3:continue
    k=self.block(a,b)
    if k==a+(b<<len4) and k:
     self.orbits.append((k,a.bit_count(),b.bit_count()))
  self.orbits.sort()
 @cache
 def block(self,x,y):
  return min(self.choices(x+(y<<self.L)))
 @cache
 def choices(self,z):
  if not z:return {0}
  L=self.L
  if L==2 or L==4:
   return {sum(1<<(i^j)for i in range(2*L)if z>>i&1)for j in range(L)}
  return {sum(1<<(((2*j+(1-i if k else i))%L)+(i//L)*L)for i in range(2*L)if z>>i&1)for j in range(L//2)for k in (0,1)}
 @cache
 def tail(self,i,a,b,n):
  if not a+b:return [()]
  if not n:return []
  return [(q,*r)for j in range(i,len(self.orbits)) for q,u,v in [self.orbits[j]] if u<=a and v<=b for r in self.tail(j,a-u,b-v,n-1)]
 @cache
 def head(self,a):
  return [sum(1<<i for i in p)for p in combinations(range(1,self.base),a)]
 @cache
 def entries(self,t,d):
  return [(x,y,*rest)for a,b in product(range(t+1),range(d+1))for x in self.head(a)for y in self.head(b)for rest in self.tail(0,t-a,d-b,self.num)]
 @cache
 def depth(self,p):
  a,b,*v=p
  assert len(v)<=self.num
  num=fac(self.num)//fac(self.num-len(v))//prod(fac(c)for c in Counter(v).values())
  return num*prod(len(self.choices(z))for z in v)
 @cache
 def blades(self,p):
  x,y,*w=p
  for i,z in enumerate(w):
   s=self.base+self.L*i
   x|=(z&self.mask)<<s
   y|=(z>>self.L)<<s
  return x,y
 def canon(self,x,y=0):
  a=x&self.root;b=y&self.root;w=[]
  x>>=self.base;y>>=self.base
  while x or y:
   u=self.block(x&self.mask,y&self.mask)
   if u:w.append(u)
   x>>=self.L;y>>=self.L
  return a,b,*sorted(w)
 def delete(self,p,second=True):
  x,y=self.blades(p)
  u=y if second else x
  while u:
   v=u&-u;u-=v
   yield self.canon(x,y^v)if second else self.canon(x^v,y)
 @cache
 def forced(self,x):
  L=self.base
  for i in [0]+[self.base+self.L*j for j in range(self.num)]:
   k=self.L if i else L
   for j in range(0,k,2):
    if (2|1<<(i+j)|1<<(i+j+1))==x or ((1<<(L-1))|1<<(i+j+1)|1<<(i+(j+2)%k))==x:return True
  return False
 def distinct(self,p):
  x,y=self.blades(p)
  return not (x&y)
 @cache
 def view(self,t,d):
  return [p for p in self.entries(t,d) if self.distinct(p)]
 def test(self,nm):
  n=self.n
  with open(nm,'w')as out:
   print(n,self.base,self.L,file=out)
   for t,d in [(0,0),(2,0),(3,0),(3,2),(3,3)]:
    v=self.entries(t,d);w=self.view(t,d)
    assert sum(map(self.depth,v))==comb(n,t)*comb(n,d)
    assert sum(map(self.depth,w))==comb(n,t)*comb(n-t,d)
    print((t,d),len(v),len(w),sum(1 for p in v if self.forced(self.blades(p)[0])))
    if d==2 or t==2:continue
    for p in w:
     x,y=self.blades(p);print(x,y,file=out)
if __name__=='__main__':
 for s,L in [(8,4),(2,2)]:
  C=Cases(s,L)
  C.test('hmark%d.dat'%s)

