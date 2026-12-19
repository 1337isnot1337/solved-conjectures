from game import *
@lru_cache(200000)
def solve2(W,r,k):
 if len(W)<=2:return True
 if len(W)==3:return (r+k)!=abs(W[0][1])
 if abs(r-k)>sum(abs(t) for i,x in enumerate(W[:-1])for t in x[i+1:-1]):return True
 for a,b in ((r,k),(k,r)) if r!=k else [(r,k)]:
  for i,s in sorted(opt(W,a),key=lambda p: (-W[p[0]].count(a*p[1]),-sum(t*t for t in W[p[0]]))):
   if all(solve2(A,u,b) for A,u,j in branches(W,a,i,s)): return True
 return False
if __name__=='__main__':
 import random
 random.seed(42)
 for n in range(2,10):
  bad=[]
  for t in random.sample(range(1<<(n*(n-1)//2)),min(1<<(n*(n-1)//2),300)):
   W=tournament(n,t)
   for k in range(1+n*(n-1)//2%2,n*(n-1)//2+2,2):
    if not solve2(W,1,k):
     bad.append((t,k))
     break
   if len(bad)>=4:break
  print(n,bad,solve2.cache_info(),flush=True)
  if bad:print(tournament(n,bad[0][0]));break
