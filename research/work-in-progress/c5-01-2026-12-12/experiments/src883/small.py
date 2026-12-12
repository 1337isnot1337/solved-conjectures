from itertools import permutations,combinations,product
from collections import defaultdict
from functools import lru_cache

def sequence(k,p,s,n):
 iedges=lambda r: [sum(a<=i for a in r) for i in range(k+1)]
 a=iedges(p);b=iedges(s)
 ans=[]
 for j in range(1,n+1):
  @lru_cache(None)
  def cnt(t):
   if t==(k,)*j:return 1
   c=0
   for i in range(j):
    if t[i]==k or i>0 and t[i]+1 in p:continue
    z=list(t)
    while True:
     z[i]+=1
     if i+1==j or z[i] not in s:break
     i+=1
     if z[i]==k: break
    if all(b[u]==a[v] for u,v in zip(z,z[1:])):c+=cnt(tuple(z))
   return c
  ans.append(cnt((0,)*j))
 return tuple(ans)

if __name__=='__main__':
 dc=defaultdict(list)
 for d in [2,3]:
  for k in range(d+1,2*d):
   m=k-d
   vals=range(1,k+1)
   for p in combinations(vals,m):
    for s in combinations(set(vals)-set(p),m):
     if p>s or (tuple(k+1-u for u in s[::-1]),tuple(k+1-u for u in p[::-1]))<(p,s):continue
     dc[sequence(k,p,s,5)].append((k,''.join('P' if i in p else 'S' if i in s else '.' for i in vals)))
 for v,t in sorted(dc.items()): print(v,t)
