from game import *
import random
def score(q,W,r):
 i,s=q
 return (-sum(t*t for t in W[i])+10000*(i==len(W)-1),-W[i].count(r*s))
@lru_cache(50000)
def prog(W,r):
 if len(W)<=5:return good(W,r)
 for i,s in sorted(opt(W,r),key=lambda q:score(q,W,r)):
  if all(prog(A,u) for A,u,j in branches(W,r,i,s)):return True
 return False
random.seed(43)
for n in range(5,10):
 bad=[]
 for t in random.sample(range(1<<(n*(n-1)//2)),100):
  W=tournament(n,t)
  if not prog(W,1):
   bad.append(t)
   if len(bad)>1:break
 print(n,bad,prog.cache_info(),flush=True)
 if bad:
  W=tournament(n,bad[0]);print(W)
  for i,s in opt(W,1):
   print(i,s,[(j,u,good(A,u))for A,u,j in branches(W,1,i,s) if not prog(A,u)])
  break
