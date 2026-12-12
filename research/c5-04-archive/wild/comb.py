import math,functools,itertools
for k in (5,6,7):
 e=list(itertools.combinations(range(k),2))
 nbr=[sum(1<<j for j,t in enumerate(e) if not (set(s)&set(t))) for s in e]
 @functools.lru_cache(None)
 def go(use):
  if not use:return (1,)+(0,)*len(e)
  a=use&-use;i=a.bit_length()-1
  out=list(go(use-a));x=use&nbr[i]
  while x:
   b=x&-x;x-=b;j=b.bit_length()-1
   for q,v in enumerate(go(use-a-b)[:-1]):out[q+1]+=v
   y=x&nbr[j]
   while y:
    c=y&-y;y-=c
    for q,v in enumerate(go(use-a-b-c)[:-2]):out[q+2]+=v
  return tuple(out)
 v=go((1<<len(e))-1);print(k, v, sum(v[max(len(e)-15,0):])//math.factorial(k-1),go.cache_info(),flush=True)
