from functools import lru_cache
@lru_cache(None)
def parts(n,h):
 if n==0:
  yield () ;return
 for s in range(1,min(n,h)+1):
  for t in partitions[n-s,s]:yield (s,)+t
partitions={}
def p(n,h):
 if (n,h) in partitions:return partitions[n,h]
 t=[()] if n==0 else [(s,)+u for s in range(1,min(n,h)+1) for u in p(n-s,s)]
 partitions[n,h]=t
 return t
from math import prod
def options(m,h):
 return [( (1<<h)*prod((1<<(2*s))-(1<<s)+1 for s in T),T ) for T in p(m-h,h+1) if not T or len(T)*(1<<h)>=14]
for m in range(8,35):
 sets=[options(m,h)for h in range(1,4)]
 best1=max([s for s,t in sets[0]],default=0)
 best=max([s for v in sets for s,t in v]+[4**(m-2)])
 print(m,[len(v)for v in sets],round(best1/4**m,4),round(best/4**m,4),round((12*best+3*best1)/4**m,3))
