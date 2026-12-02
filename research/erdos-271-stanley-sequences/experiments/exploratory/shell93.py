from math import gcd
from collections import Counter
from functools import cache
b=93
seventeen=(0,7,12,16,18,23,35,41,42,53,57,62,69,74,78,80,92)
def bits(a):return sum(1<<x for x in set(a))
full=(1<<b)-1
def modular(d,b):
 return all((2*y-x)%b not in d for x in d for y in d if x!=y) and len({(2*y-x)%b for x in d for y in d if x<=y})==b
def mask31():
 def walk(d,k):
  if len(d)==8:
   if modular(d,31):yield d
   return
  for x in range(k,31):
   if all((2*x-y)%31 not in d and (2*y-x)%31 not in d and (2*y-x)%31!=x for y in d):yield from walk(d+(x,),x+1)
 return list(walk((0,),1))
def orbit(d):
 patterns=set()
 for a in range(1,b):
  if gcd(a,b)!=1:continue
  shape=sorted({(a*x)%b for x in d})
  for z in shape:
   e=tuple(sorted((u-z)%b for u in shape))
   if modular(e,b):
    for shift in range(b-e[-1]):patterns.add(tuple(u+shift for u in e))
 return patterns
def cross(a,d):return {b+2*y-z for y in d for z in d if 0<=b+2*y-z<b}.isdisjoint(a)
def mix(a,d):return len({(2*y-x)%b for y in d for x in a})==b
def front(a,d):
 allowed=full^bits(2*y-b-r for y in a for r in d if 0<=2*y-b-r<b)
 needed=sorted(set(range(b))-set(d)-{2*y-x for x in d for y in d if x<y})
 opts=[bits(2*y-b-r for y in a if 0<=2*y-b-r<b) for r in needed]
 return allowed,opts
def pools():
 a=orbit(seventeen);d=set()
 for e in mask31():
  for root in [(0,1),(0,2)]:
   for v in [[i+3*j for i in root for j in e],[i+31*j for i in e for j in root]]:d.update(orbit(v))
 return a,d
if __name__=='__main__':
 A,D=pools()
 print('pools',len(A),len(D),flush=True)
 counts=Counter()
 for a in sorted(A):
  for d in sorted(D):
   counts['pairs']+=1
   if not cross(a,d) or not cross(d,a):continue
   counts['safe cross']+=1
   if not mix(a,d) or not mix(d,a):continue
   counts['mixed basis']+=1
   v,need=front(a,d);w,want=front(d,a);possible=v&w
   if not possible&1 or any(not x&possible for x in need+want):continue
   counts['seam']+=1
   if counts['seam']<=3:print('seam',a,d,possible,flush=True)
 print(counts,flush=True)
