from canon import *
from tall import removals
from itertools import product
from check import strips
@cache
def horiz(l):
 return [tuple(x for x in b if x) for b in product(*(range(j,k+1) for j,k in zip(l[1:]+(0,),l)))]
@cache
def bstar(p):
 c=Counter()
 for l in parts(sum(p)):
  k=strips(l,p,False)
  if k:c.update({s:k for s in horiz(l)})
 return c
@cache
def lower(l,p):
 if not p:return int(l==(1,)*len(l))
 k=p[-1]
 return k*0+sum(lower(z,p[:-1]) for j,z in removals(l) if j==k)
@cache
def lowerstar(s,q):
 return sum(lower(t,q) for t in horiz(s))
@cache
def subsets(p,d):
 if not p:return {():1}
 v=Counter(subsets(p[:-1],d))
 if d>=p[-1]:
  for q,m in subsets(p[:-1],d-p[-1]).items():v[q+(p[-1],)]+=m
 return v
def aux(s,p):return sum(m*lowerstar(s,q) for q,m in subsets(p,sum(s)).items())
if __name__=='__main__':
 import sys
 for n in range(2,int(sys.argv[1])+1):
  bad=0;pos=0;zero=0;start=999;first=None
  for p in parts(n):
   if 1 in p:continue
   b=bstar(p)
   for d in range(min(n,10)+1):
    for s in parts(d):
     v=b[s];w=aux(s,p)
     if v>w:
      if first is None:first=(p,s,v,w)
      bad+=1
     elif w>v:pos+=1
     else:zero+=1
     if w!=v:start=min(start,d-p[0])
  print(n,bad,pos,zero,start,first,flush=True)
  strips.cache_clear();bstar.cache_clear()
