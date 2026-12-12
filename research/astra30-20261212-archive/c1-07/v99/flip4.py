from itertools import permutations,combinations,product
from collections import Counter
A=range(4); B=range(4,10); C=range(10,16)
def fn():
 for u,v in product(permutations((0,2,4),2),repeat=2):
  h=[set() for _ in range(16)]
  def join(x,y):
   h[x].add(y);h[y].add(x)
  for cycle in (A,B,C):
   for i,x in enumerate(cycle):
    join(x,cycle[(i+1)%len(cycle)])
  for base,y in [(4,u),(10,v)]:
   join(0,base+1);join(2,base+3)
   join(1,base+y[0]);join(3,base+y[1])
  def available(parity):
   lhs=[i for i in B if i%2==parity]
   rhs=[i for i in C if i%2!=parity]
   for es in combinations(product(lhs,rhs),4):
    d=Counter(x for e in es for x in e)
    if all(d[x]+len(h[x])==4 for x in lhs+rhs):yield es
  for l,r in product(available(0),available(1)):
   a=[set(z) for z in h]
   for i,j in l+r:
    a[i].add(j);a[j].add(i)
   if any(len(a[i]&a[j])>2 for i,j in combinations(range(16),2)):continue
   yield a
if __name__=='__main__':
 r=list(fn())
 print(len(r))
 if r:print(r[0])
