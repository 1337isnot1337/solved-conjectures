import itertools as it
from fractions import Fraction as Q
from math import prod
from collections import defaultdict
def exact(p,j):return (p**(j+1)-1)//(p-1)
def val(a,q):
 i=0
 while a%q==0: i+=1;a//=q
 return i
def check(ps,cap):
 laws={}
 for p in ps:
  mass=defaultdict(dict)
  for exponent in range(1,cap+1):
   chain=(0,exponent) if exponent not in (3,5) else (0,1,exponent)
   mass[chain]=Q(7,10)**exponent
   if exponent in (3,5): mass[(0,1)]-=mass[chain]
  laws[p]=mass
 fs=defaultdict(list)
 for v in it.product(range(cap+1),repeat=len(ps)):
  h=prod(p**j*exact(p,j) for p,j in zip(ps,v))
  fs[h].append(v)
 z=prod(sum(law.values()) for law in laws.values())
 check=0;deletes=0;sols=0
 for box in it.product(*laws.values()):
  test=[prod(p**a*exact(p,a) for p,a in zip(ps,v)) for v in it.product(*box)]
  assert len(set(test))==len(test)
  upper=prod(p**max(b)*exact(p,max(b)) for p,b in zip(ps,box))
  assert all(upper%h==0 for h in test)
  v=[max(b) for b in box]
  for i,p in enumerate(ps):
   assert val(upper,p)==v[i]+sum(val(exact(s,v[j]),p) for j,s in enumerate(ps) if i!=j)
  sols+=len(test)
  check+=1
 print(ps,cap,len(fs),check,sols)
for ps,cap in [([13,61,97,103],4),([7,19,31,37],5),([5,11,17,29],3),([17,19,23,67],6),([11,29,37,97,157],4)]: check(ps,cap)
