from pysat.solvers import Solver
from pysat.card import EncType
from pysat.formula import IDPool
from sat import parts
import math
from time import time
def solve(w,mode=0):
 n=len(w);p=time()
 S=Solver(name='cadical195');V=IDPool();Z=range(n)
 def X(i,A):return V.id((i,A&~(1<<i)))
 for i in Z:
  for m in range(1<<n):
   if m>>i&1:continue
   a,b=X(i,m),X(i,(1<<n)-1-m)
   S.add_clause([a,b]);S.add_clause([-a,-b])
   for j in Z:
    if j!=i and not m>>j&1:S.add_clause([-a,X(i,m|1<<j)])
 for m in range(1<<(n-1)):
  l=[X(i,m) if m>>i&1 else -X(i,m) for i in Z]
  from pysat.card import CardEnc
  S.append_formula(CardEnc.atleast([x for i,x in enumerate(l) for _ in range(w[i])],bound=sum(w)//3+1,vpool=V,encoding=EncType.seqcounter))
 S.conf_budget(8000)
 ans=S.solve_limited()
 print(w,ans,round(time()-p,3),S.nof_vars(),S.accum_stats()['conflicts'],flush=True)
 if ans:
  A=set(S.get_model())
  print([[m for m in range(1<<n) if not (m>>i&1) and X(i,m) in A and all(X(i,m^(1<<j)) not in A for j in Z if m>>j&1)] for i in Z],flush=True)
  exit()
for n in range(3,10):solve([1]*n)
for k in range(3,7):
 for n in range(4,min(8,3*k)):
  for w in parts(3*k-1,n,k):solve(w)
