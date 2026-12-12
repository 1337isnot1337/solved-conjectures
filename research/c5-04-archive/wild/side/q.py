import itertools as it
import numpy as np
from collections import Counter
from math import comb
sy=range(1,10)
tri=[sum(1<<i for i in t) for t in it.combinations(sy,3)]
Q=[(a,b,1022^a^b)for a in tri for b in tri if not a&b and a<b<1022^a^b]
# W per type count distinct lost splits already avoiding H-label of same color.
types=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
def canonical(b,i):
 a=2+i-b
 return ([(0,1)] if b else [])+[(2*j+1+b,2*j+2+b)for j in range(a)]
def costs(M,verbose=False):
 b=int(M[0][0]==0)
 i=len(M)-2
 idx=types.index((b,i))
 e=[(1<<u)+(1<<v)for u,v in M]
 pairs=e[b:]
 z=1022^(sum(e)&1022)
 h=z.bit_count()
 assert h==5+b-2*i
 rel={}
 for a in tri:
  ct=sum(t&a==t for t in pairs)
  if (b and (a&2**M[0][1]) and ct)or sum(not a&t for t in pairs)==3:
   rel[a]=-1
  elif z&a==a:rel[a]=1
  elif (z&a).bit_count()==1 and ct:rel[a]=i
  else:rel[a]=0
 def cost(a,b1,c):
  u,v,w=[rel[t] for t in (a,b1,c)]
  if min(u,v,w)<0:return -1
  hit=u+v+w
  return min(hit,2 if i==2 else (1 if b and i==1 and max((a&z).bit_count(),(b1&z).bit_count(),(c&z).bit_count())==3 else 8))
 return np.array([cost(*p)for p in Q])
def brute(b,i):
 M=canonical(b,i)
 Y=set(sy)
 S=set(range(10,16));e=set(range(16))
 N=M+[(10+2*j,11+2*j)for j in range(i)]
 g=e-set(sum((list(v) for v in N),[]))
 N+=list(zip(sorted(g-S),sorted(g&S)))
 def mark(t):
  return all((j in t)==(k in t)for j,k in N)
 H=[set(t)for t in it.combinations(sorted(S),3)if 10 in t]
 M1={t:{i for i in sy if t>>i&1} for t in tri}
 def obj(q):
  T=[M1[t]for t in q]
  if any(mark(u|{0})or mark(Y-u)for u in T):return -1
  return sum(not(mark(a|{0})or mark(S-a|{0})) and any(mark(u|a)or mark(u|(S-a))for u in T)for a in H)
 return np.array([obj(q)for q in Q])
if __name__=='__main__':
 for b,i in types:
  k=canonical(b,i)
  a=costs(k);d=brute(b,i)
  print(b,i,k,Counter(map(int,a)),Counter(map(int,d)),np.mean(d[d>=0]),np.sum(a!=d))
