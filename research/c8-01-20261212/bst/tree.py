from canon import *
def worst(n,v):
 def solve(q,t,m):
  return chi(v,q+(1,)*t)+sum(min(0,solve(q+(k,),t-k,k)) for k in range(2,min(m,t)+1))
 return solve((),n,n)
for n in range(3,26):
 vals=Counter()
 for v in parts(n):
  if v[0]<n//2-2:continue
  k=worst(n,v)
  if k<0:vals[v]+=k
 print(n,len(vals),list(vals.items())[:4],flush=True)
 chi.cache_clear()
