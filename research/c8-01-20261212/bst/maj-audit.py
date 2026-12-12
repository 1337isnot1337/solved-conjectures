from majority import data,small,actual,subsets
from stab import horiz, parts
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import combinations
@cache
def up(shape,j):
 m=len(shape)+j
 B={shape[i]-i-1 if i<len(shape) else -i-1 for i in range(m)}
 edges=[]
 for a in B:
  if a+j in B:continue
  b=sorted(B-{a}|{a+j},reverse=True)
  edges.append(tuple(h+i+1 for i,h in enumerate(b) if h+i+1))
 return edges
@cache
def growth(c,pi):
 if not pi:return {(1,)*c:1}
 ans=Counter()
 for l,m in growth(c,pi[:-1]).items():
  for v in up(l,pi[-1]):ans[v]+=m
 return ans
@cache
def zcoef(pi,u):
 c=Counter()
 for l,m in growth(0,pi).items():
  if len(l)>1 and sum(l[1:])>u:continue
  c.update({z:m for z in horiz(l) if sum(z)<=u})
 return c
@cache
def initcoef(rho):
 c=Counter()
 for col in range(9-sum(rho)):
  for l,m in growth(col,rho).items():c[l]+=m
 return c
@cache
def initcoef2(sigma,rho):
 return sum(initcoef(rho)[p] for p in horiz(sigma))
def tagged(pi,u):
 c=Counter()
 for k in range(len(pi)+1):
  for q in combinations(pi,k):
   if sum(q)<=u:c[q]+=1
 return c
ct=Counter()
for u in range(2,9):
 corr={s:Counter() for s in parts(u)}
 for n in range(2,17):
  for pi in parts(n):
   if 1 in pi:continue
   Z=zcoef(pi,8);marks=tagged(pi,u)
   for s in parts(u):
    b=Z[s];a=sum(m*initcoef2(s,q) for q,m in marks.items())
    if b>a or pi[0]>u and b!=a:raise RuntimeError((s,pi,a,b))
    if pi[0]<=u:
     k=a-b if (n-len(pi))%2 else b
     corr[s][n]+=k
     ct['difference']+=1
    else:ct['stability']+=1
 for s in parts(u):
  mk,c,f=data(s)
  if c!=corr[s] or any(v!=initcoef2(s,q) for q,v in mk.items()):raise RuntimeError((s,c,corr[s]))
  ct['shape']+=1
print(ct)
