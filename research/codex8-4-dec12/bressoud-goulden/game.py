from functools import lru_cache
from itertools import combinations
def aug(W):
 b=[sum(row)for row in W]
 return tuple(tuple(row)+(-s,)for row,s in zip(W,b))+(tuple(b)+(0,),)
def tournament(n,t):
 A=[[0]*n for _ in range(n)]
 for k,(i,j) in enumerate(combinations(range(n),2)):
  A[i][j]=1-2*(t>>k&1);A[j][i]=-A[i][j]
 return aug(A)
def contract(W,i,j):
 a,b=sorted((i,j))
 S=[x for x in range(len(W))if x!=b]
 return tuple(tuple(0 if x==y else W[x][y]+(W[b][y]if x==a else (W[x][b]if y==a else 0))for y in S) for x in S)
def opt(W,r):
 for i,row in enumerate(W):
  for sign in (1,-1):
   if max(sign*t for t in row)>r:continue
   yield i,sign
def branches(W,r,i,s):
 return [(contract(W,i,j),r-s*x,j) for j,x in sorted(enumerate(W[i]),key=lambda p:-s*p[1])if j!=i and s*x!=r]
@lru_cache(200000)
def solve(W,r):
 if len(W)<=2:return True
 if len(W)==3:return abs(W[0][1])<=r
 for i,s in sorted(opt(W,r),key=lambda p: (-W[p[0]].count(r*p[1]),-sum(t*t for t in W[p[0]]))):
  if all(solve(A,u) for A,u,j in branches(W,r,i,s)): return True
 return False
def explain(W,r):
 for i,s in opt(W,r):
  bad=[(j,u)for A,u,j in branches(W,r,i,s) if not solve(A,u)]
  print(i,s,bad)
if __name__=='__main__':
 import random
 random.seed(42)
 for n in range(2,11):
  bad=[]
  for t in random.sample(range(1<<(n*(n-1)//2)),min(1<<(n*(n-1)//2),300)):
   W=tournament(n,t)
   if not solve(W,1):
    bad.append(t)
    if len(bad)>=5:break
  print(n,bad,solve.cache_info(),flush=True)
  if bad:
   W=tournament(n,bad[0]); print(W);explain(W,1);break
from collections import Counter
@lru_cache(None)
def dist(W):
 if len(W)<=2:return {0:1}
 c=Counter()
 for i in range(len(W)-1):
  t=-W[i][-1]
  for w,b in dist(contract(W,i,len(W)-1)).items():
   c[w+t]+=b
 return c
def prim(W,r):
 p=dist(W)
 return [p.get(k-r,0)-p.get(k+r,0) for k in range(1,max(p)+r+1)]
def good(W,r):return min(prim(W,r))>=0
