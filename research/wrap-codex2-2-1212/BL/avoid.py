from pysat.solvers import Solver
from pysat.formula import IDPool
from itertools import combinations
from functools import lru_cache
from time import time
def counter(n):
 p=time();R=range(n);V=IDPool();s=Solver(name="cadical195")
 J=(1<<n)-1
 D={}
 def atom(f):
  if f not in D: D[f]=V.id(('E',f))
  return D[f]
 @lru_cache(None)
 def bad(m,b):
  z=V.id((m,b));U=J^(m|b)
  if not U&(U-1):
    a=m|U;F=[];q=a
    while q:
     if q&(q-1):F.append(atom(q))
     q=(q-1)&a
    s.add_clause([-z]+F);return z
  for i in R:
   x=1<<i
   if x&U:s.add_clause([-z]+[bad(m|x,b|(1<<j)) for j in R if (1<<j)&(U^x)])
  return z
 s.add_clause([bad(0,0)]);s.add_clause([bad(1,2)])
 for x,y in combinations(D,2):
  if (x&y).bit_count()==1:s.add_clause([-D[x],-D[y]])
 for a in D:
  if a.bit_count()==2:s.add_clause([-D[a]]) # pair components can be removed for odd (force it on opponent)
 print('prep',n,s.nof_vars(),round(time()-p,3),flush=True)
 s.conf_budget(150000)
 ans=s.solve_limited()
 print(n,ans,round(time()-p,3),s.accum_stats()['conflicts'],flush=True)
 if ans:
  M=set(s.get_model());F={a for a in D if D[a] in M}
  print([a for a in F if not any(a&b==b and a!=b for b in F)],flush=True)
  return 1
for n in range(3,12,2):
 if counter(n):break
