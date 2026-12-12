from pysat.solvers import Solver
from pysat.formula import IDPool
from itertools import combinations
from functools import lru_cache
from time import time
def counter(n,mode=0):
 p=time();R=range(n);V=IDPool();s=Solver(name="cadical195")
 @lru_cache(None)
 def bad(m,b):
  z=V.id((m,b))
  if (m|b).bit_count()==n:
   if m.bit_count()<=1:s.add_clause([-z])
   return z
  options=[]
  for i in R:
   x=1<<i
   if x&(m|b):continue
   w=V.id((m,b,i));options.append(w)
   if ((m|b|x).bit_count()==n):s.add_clause([-w,bad(m|x,b)])
   else:
    for j in R:
     y=1<<j
     if y&(m|b|x):continue
     s.add_clause([-w,bad(m|x,b|y)])
  s.add_clause([-z]+options)
  return z
 if mode==0:
  s.add_clause([bad(0,0)]);s.add_clause([V.id((0,0,0))])
 elif mode==1:
  for i in R:s.add_clause([bad(1<<i,0)])
  s.add_clause([V.id((1,0,1))])
 elif mode==2:
  for i in R:
   for j in R:
    if i==j:continue
    s.add_clause([bad(1<<i,1<<j)])
  s.add_clause([V.id((1,2,2))])
 Z=(1<<n)-1
 m=(n+(mode<2))//2
 if mode==1:m+=0 # n odd, first double
 A={sum(1<<x for x in l) for l in combinations(R,m)}
 print('prep',n,mode,len(A),s.nof_vars(),round(time()-p,3),flush=True)
 # terminal wins need some winning set with no one-intersections
 D={}
 for a in A:
  t=[];b=a
  while b:
   if b.bit_count()>=3 or b.bit_count()==2:
    u=V.id(('E',b));t.append(u);D[b]=u
   b=(b-1)&a
  s.add_clause([-V.id((a,Z^a))]+t)
 for x,y in combinations(D,2):
  if (x&y).bit_count()==1:s.add_clause([-D[x],-D[y]])
 s.conf_budget(30000);ans=s.solve_limited()
 print(n,mode,ans,round(time()-p,3),s.accum_stats()['conflicts'],flush=True)
 if ans:
  M=set(s.get_model());F={a for a in D if D[a] in M}
  print([a for a in F if not any(a&b==b and a!=b for b in F)],flush=True)
  return 1
for n in range(3,12):
 if counter(n):break
 if n%2 and counter(n,1):break
