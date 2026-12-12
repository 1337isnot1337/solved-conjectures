from itertools import combinations as co
from collections import Counter
V=range(5); E=list(co(V,2))
covers=[I for I in co(range(10),3) if len(set(sum((E[i] for i in I),())))==5]
print(len(covers))
def valid(z,l):
 v=[0]*5
 for x,(a,b) in zip(z,E):
  v[a]+=x;v[b]+=x
 return min(v)>=l and max(v)<=2*l
def vectors(l,n=10,s=None):
 if s is None:s=3*l
 if n==1:yield (s,);return
 for i in range(max(0,s-l*(n-1)),1+min(l,s)):
  for rest in vectors(l,n-1,s-i):yield (i,)+rest
for l in range(1,4):
 total=0
 for z in vectors(l):
  if not valid(z,l):continue
  total+=1
  for iv in covers:
   q=[a-int(i in iv) for i,a in enumerate(z)]
   if min(q)>=0 and max(q)<l and valid(q,l-1):break
  else: print('hole',l,z);break
 print(l,total)
