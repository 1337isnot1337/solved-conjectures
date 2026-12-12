from itertools import combinations as C
from functools import lru_cache
def faces(A):return [A-{x} for x in sorted(A)]
def asc(A):return ''.join(map(str,sorted(A)))
def conflicts(A,B):return len(A&B)>=3
def extend(P,k):
 if len(P)==k:yield P;return
 U=frozenset.union(*P)
 for f in faces(P[-1]):
  for y in sorted(U-P[-1])+[len(U)]:
   a=f|{y}
   if not any(conflicts(a,b) for b in P[:-1]): yield from extend(P+(a,),k)
def cover(P):
 d=len(P)//2
 V=frozenset.union(*P)
 forced={P[i]&P[i+1] for i in range(0,len(P),2)}
 other=[]
 for X in C(V,4):
  X=frozenset(X)
  if any(t<=X for t in forced):continue
  if any(conflicts(P[i],X) and any(conflicts(P[j],X)for j in range(i+1,len(P),2)) for i in range(0,len(P),2)):other.append(X)
 hits={}
 for i,X in enumerate(other):
  for t in faces(X):hits[t]=hits.get(t,0)|(1<<i)
 @lru_cache(None)
 def solve(bits,budget):
  if not bits:return ()
  if not budget:return
  if bits.bit_count()>budget*max((mask&bits).bit_count() for mask in hits.values()):return
  j=(bits&-bits).bit_length()-1
  for t in sorted(faces(other[j]),key=lambda t:-(bits&hits[t]).bit_count()):
   sol=solve(bits&~hits[t],budget-1)
   if sol is not None:return (asc(t),)+sol
 for i in range(2*d+1):
  s=solve((1<<len(other))-1,i)
  if s is not None:return len(forced)+len(s),list(map(asc,forced))+list(s),other
 return 3*d+1,[],other
def reps(d):
 A=frozenset(range(4)); B=frozenset((0,1,2,4)); C=frozenset((0,1,4,5))
 yield from extend((A,B,C),2*d)
if __name__=='__main__':
 from collections import Counter
 for d in (2,3,4,5):
  count=Counter()
  for P in reps(d):
   cost,s,o=cover(P)
   if cost not in count:print('d',d,'cost',cost,list(map(asc,P)),s,list(map(asc,o)),flush=True)
   count[cost]+=1
   if cost>3*d:break
   if sum(count.values())>=5000:break
  print('d',d,count,flush=True)
