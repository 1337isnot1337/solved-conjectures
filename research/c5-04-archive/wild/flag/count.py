from functools import lru_cache
from itertools import combinations
from math import factorial
for n in (5,6,7):
 e=[(1<<a)|(1<<b)for a,b in combinations(range(n),2)]
 J=[sum(1<<i for i,u in enumerate(e)if not u&v)for v in e]
 @lru_cache(None)
 def rec(S):
  if not S:return [1]+[0]*12
  T=S&(S-1)
  r=rec(T)[:]
  U=J[(S^T).bit_length()-1]&T
  while U:
   a=U&-U;U-=a
   for k,h in enumerate(rec(T^a)[:-1]):r[k+1]+=h
   V=J[a.bit_length()-1]&U
   while V:
    b=V&-V;V-=b
    for k,h in enumerate(rec(T^a^b)[:-2]):r[k+2]+=h
  return r
 f=rec((1<<len(e))-1);p=sum(f[max(0,len(e)-15):]);print(n,f,p,p/factorial(n-1))
