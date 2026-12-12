import itertools as it
import math
from flint import fmpz_mat as M
from collections import Counter
from functools import cache

G0=((0,0,1,1,1,0),(0,0,1,1,1,0),(1,1,0,1,0,0),(1,1,1,0,0,0),(1,1,0,0,0,1),(0,0,0,0,1,0))
def dot(x,y):
 return sum(a*b for a,b in zip(x,y))

def eigen(g):
 n=len(g)
 A=M([list(r) for r in g])
 for poly,m in A.charpoly().factor()[1]:
  if poly.degree()!=1:continue
  e=-int(poly[0])
  B=M(A)
  for i in range(n):B[i,i]=-e
  V,d=B.nullspace()
  assert d==m
  def trim(j):
   r=tuple(int(V[i,j]) for i in range(n))
   m=math.gcd(*r)
   return tuple(x//m for x in r)
  yield e,tuple(trim(j) for j in range(m))

def plus(g,cols,pattern):
 k=len(cols)
 n=len(g)
 a=[[0]*k for j in range(k)]
 for flag,(i,j) in zip(pattern,it.combinations(range(k),2)):
  a[i][j]=a[j][i]=flag
 return tuple(r+tuple(v[i] for v in cols) for i,r in enumerate(g))+tuple(v+tuple(a[j]) for j,v in enumerate(cols))

def ext(g,modes,k):
 n=len(g)
 valid=[r for r in it.product((0,1),repeat=n) if all(dot(r,v)==0 for v in modes.values())]
 for cols in it.combinations_with_replacement(valid,k):
  for pattern in it.product((0,1),repeat=k*(k-1)//2):
   b=plus(g,cols,pattern)
   if any(not any(y) for y in b[-k:]):continue
   yield b,cols,pattern

def connected(g):
 u={0}
 while True:
  w=u|{j for i in u for j,y in enumerate(g[i]) if y}
  if w==u:return len(w)==len(g)
  u=w

def grow(g,es,k,cut=0,level=1):
 old={e:vs[0] for e,vs in eigen(g) if e in es}
 assert len(old)==len(es)
 n=len(g);sigs=[(1,)+s for s in it.product((1,-1),repeat=n+k-1) if all(dot((1,)+s,v) for v in old.values())]
 C=Counter();record=[]
 for b,cols,pat in ext(g,old,k):
  C['graph']+=1
  for e,vs in eigen(b):
   if e in es or len(vs)!=1 or e in (-1,0,1):continue
   v,=vs
   if not any(v[n:]):continue
   C['newmode']+=1
   hit=sum(dot(s,v)==0 for s in sigs)
   if hit==0:continue
   C[round(hit/len(sigs),4)]+=1
   if hit==len(sigs):
    print('all miss',b,es,e,'connected=',connected(b),flush=True)
   if hit/len(sigs)>=cut:
    record.append((hit/len(sigs),b,e,cols,pat,v))
 print('n,k',n,k,C,'from',len(sigs),'sigs')
 return sorted(record,reverse=True)

if __name__=='__main__':
 print(list(eigen(G0)))
 for k in range(1,4):
  R=grow(G0,{0,-1,1},k,0)
  for v in R[:9]:
   f,b,e,c,p,x=v
   print(f,e,[''.join(map(str,z)) for z in c],p,x)
