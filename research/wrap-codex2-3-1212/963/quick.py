from math import gcd
from itertools import combinations
from random import sample
def greed(v):
 z=0;s=[]
 for x in sorted(v):
  if x>z:s.append(x);z+=x
 return s
def check(n,p,k):
 h=n//2
 for t in range(1,h+1):
  seq=greed(min(t*x%n,-t*x%n) for x in p)
  if len(seq)>=k:return True
 return False
for k in range(3,7):
 for n in range(2**k+1,4*2**k,2):
  h=n//2; m=2**(k-1)
  if h<=m+5 and m<=16:
   c=combinations(range(1,h+1),m)
  else:
   c=(sample(range(1,h+1),m) for t in range(200))
  p=next((p for p in c if not check(n,p,k)),None)
  if p: print('fail',k,n,p,flush=True);break
 else:print('no bad set',k,flush=True)
