from pathscan import *
from collections import Counter
def check(P,mask=None):
 V=frozenset.union(*P)
 O=cover(P)[2]
 supports=[frozenset(faces(e)) for e in P]
 anchored=list(x for x in O if not x in P)
 if mask is None: mask=(1<<len(anchored))-1
 def sol(xs,dep):
  if not xs:return True
  if not dep:return False
  a,xs0=xs[0],xs[1:]
  return any(sol([b for b in xs0 if not t<=b],dep-1) for t in faces(a))
 def aug(xs,n):
  if n==0:return ()
  for j,x in enumerate(xs[:len(xs)-n+1]):
   s=aug([y for y in xs[j+1:] if not conflicts(x,y)],n-1)
   if s is not None:return (x,)+s
 @lru_cache(None)
 def rec(mask):
  X=[x for j,x in enumerate(anchored) if mask>>j&1]
  if sol(X,len(P)):return
  opts=aug(list(P)+X,len(P)//2+1)
  if opts is None:return X
  for t in opts:
   if t in anchored:
    y=rec(mask^(1<<anchored.index(t)))
    if y is not None:return y
 return rec(mask)
c=Counter()
for P in reps(3):
 cost,s,o=cover(P)
 c[cost]+=1
 if cost>9:
  fail=check(P)
  if fail is not None:
   print("FAIL", list(map(asc,P)), list(map(asc,fail)));break
print(c)
