from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
def check(pattern,s=-1,ad=0,mx=120):
 @lru_cache(None)
 def dfs(x):
  if x.bit_length()>400:raise OverflowError
  a=0
  for j in range((2*x+ad+abs(s)).bit_length()+1):
   h=1<<j
   bit=pattern[j%len(pattern)]
   if x//h%2==bit:continue
   bonus=0
   if s!=-1 and (x+s+1)%h==0 and ((s//h)%2)==1-bit:bonus=s+1
   for y in reversed(range(x%h+bit*h,2*x+ad+bonus+1,2*h)):
    a=max(a,1+dfs(y))
  return a
 try:
  for i in range(mx):
   v=dfs(i)
   if v>100:print("large",i,v);break
  else: print("OK",pattern,s,ad,dfs.cache_info())
 except (OverflowError,RecursionError) as e:print("stop",pattern,s,ad,i,dfs.cache_info())
for p in [[1],[0,1],[1,0],[1,0,1]]:
 for ad in [0,1]:
  for s in [-1,0,1,2]: check(p,s,ad,40)
