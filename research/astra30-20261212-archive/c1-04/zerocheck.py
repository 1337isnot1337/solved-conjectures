from itertools import combinations,permutations
from pysat.solvers import Solver
from pysat.formula import IDPool
from time import process_time
def matrix(mask,n):
 r=[[i==j for j in range(n)]for i in range(n)]
 E=[]
 for k,(i,j) in enumerate(combinations(range(n),2)):
  if mask>>k&1:
   r[i][j]=True;E.append((i,j))
 for i in reversed(range(n)):
  for j in range(i+1,n):
   if r[i][j]:
    for l in range(j+1,n):
     r[i][l]|=r[j][l]
 for i,j in E:
  for k in range(i+1,j):
   if r[i][k] and r[k][j] and ((i,k) not in E or (k,j) not in E):return None
 return [[int(not r[i][j])+int(i!=j and r[j][i] and (j,i) not in E)for j in range(n)]for i in range(n)]
def sat(c,k,zero=True):
 n=len(c);V=range(n*k)
 pool=IDPool(); sol=Solver(name="cadical195");add=sol.add_clause
 def b(i,j):
  return pool.id((i,j)) if i<j else -pool.id((j,i))
 for i,j,l in combinations(V,3):
  add([b(i,j),b(j,l),b(l,i)])
  add([b(j,i),b(l,j),b(i,l)])
 for i in range(n):
  for m in range(k-1):
   add([b(i*k+m,i*k+m+1)])
 for i,j in permutations(range(n),2):
  d=c[i][j]
  for m in range(k-d):add([b(i*k+m,j*k+m+d)])
  if d: add([b(j*k+m+d-1,i*k+m) for m in range(k-d+1)])
 ans=sol.solve()
 sol.delete()
 return ans
if __name__=='__main__':
 for n in (4,5,6,7):
  cnt=0
  import random
  gen=random.Random(52)
  for a in range(1<<(n*(n-1)//2)) if n<=5 else (gen.getrandbits(n*(n-1)//2) for _ in range(5000)):
   c=matrix(a,n)
   if c is None:continue
   cnt+=1
   if not sat(c,n//2):
    print('failure',n,a,*[''.join(map(str,row)) for row in c],flush=True);break
  else: print('OK',n,cnt, flush=True)
