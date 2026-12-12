from itertools import permutations,combinations,product
from collections import defaultdict
from time import time
from pysat.formula import IDPool
from pysat.solvers import Solver
def partitions(a):
 if not a:
  yield ()
  return
 for i,t in enumerate(a[1:],1):
  for m in partitions(a[1:i]+a[i+1:]):yield ((a[0],t),)+m
def basic(n,modelname='cadical195'):
 C=range(6);V=range(n);q=n//6
 ID=IDPool();f=ID.id
 s=Solver(name=modelname);cl=s.add_clause
 def edge(i,j):return (min(i,j),max(i,j))
 def var(i,j,c):return f((*edge(i,j),c))
 def options(i,j):
  if i==j or min(i,j)==0:return (max(i,j)//q,)
  return [c for c in C if q>2 or c not in (i//q,j//q)]
 for i in V:
  for j in range(i+1):
   a=options(i,j)
   cl([var(i,j,c)for c in a])
   for c,d in combinations(a,2):cl([-var(i,j,c),-var(i,j,d)])
   for c in C:
    if c not in a:cl([-var(i,j,c)])
 for i,c in product(V,C):
  y=[var(i,k,c)for k in V if c in options(i,k)]
  for z in combinations(y,q+1):cl([-u for u in z])
  for z in combinations(y,len(y)-q+1):cl(list(z))
 for i,j in combinations(V,2):
  def pair(x,y):return f(('p',i,j,min(x,y),max(x,y)))
  for v in V:
   for a,b in product(options(i,v),options(j,v)):
    if a!=b:cl([-var(i,v,a),-var(j,v,b),pair(a,b)])
  for p in partitions(tuple(C)):cl([-pair(*t)for t in p])
 return s,var
def roots():
 B=tuple(range(1,6));seen=set()
 def rec(i,left,L):
  if i==6:
   a=tuple(L)
   if a in seen:return
   for p in permutations(B):
    m=(0,)+p
    q=[None]*5
    for i,(j,k) in enumerate(L,1):q[m[i]-1]=tuple(sorted([m[j],m[k]]))
    seen.add(tuple(q))
   yield a;return
  for j in B:
   if i==j or left[j]==0:continue
   left[j]-=1
   for k in range(j,6):
    if i==k or left[k]==0:continue
    left[k]-=1
    yield from rec(i+1,left,L+[(j,k)])
    left[k]+=1
   left[j]+=1
 yield from rec(1,[0]+[2]*5,[])
def check(A):
 n=len(A)
 assert all(A[i][j]==A[j][i]for i,j in product(range(n),repeat=2))
 assert all(A[i].count(c)==n//6 for i,c in product(range(n),range(6)))
 assert all(A[i][i]==A[0][i]for i in range(n))
 for i,j in combinations(range(n),2):
  for p in combinations(range(n),3):
   if len({A[k][t]for k in (i,j)for t in p})==6:raise ValueError((i,j,p))
if __name__=='__main__':
 import sys
 t=time()
 s,var=basic(12,sys.argv[1] if len(sys.argv)>1 else 'cadical195')
 R=list(roots());print('cases',len(R),s.nof_vars(),s.nof_clauses(),flush=True)
 for j,x in enumerate(R):
  a=[var(1,i*2+k,c)for i,z in enumerate(x,1)for k,c in enumerate(z)]
  y=s.solve(assumptions=a)
  print(j,x,y,s.accum_stats()['conflicts'],round(time()-t,2),flush=True)
  if y:
   L=set(s.get_model());A=[[next(c for c in range(6)if var(i,j,c) in L)for j in range(12)]for i in range(12)]
   check(A)
   for row in A:print(*row)
   break
