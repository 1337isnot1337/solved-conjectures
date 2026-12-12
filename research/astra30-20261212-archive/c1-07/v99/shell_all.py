from shell24 import *
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType,IDPool
from collections import defaultdict
from time import time
import sys,json
from functools import cache
reps=cache(reps)
def run(t):
 R=reps();s=R[t];a=seed(s)
 A=[mask(row) for row in a]
 Q={(i,j):12*(i==j)+2-int(j in a[i])-len(a[i]&a[j]) for i in range(24) for j in range(i,24)}
 def choices():
  for i in range(5):
   for S in combinations(range(5,21),3):yield(i,)+S
  for k in [3,2,1,0]:
   for W in combinations(range(21,24),k):
    for S in combinations(range(5,21),2):yield S+W
 pool=IDPool()
 with Solver(name='cadical195') as sa:
  cols={};class3=defaultdict(list)
  by=defaultdict(list)
  def exact(li,k):sa.append_formula(CardEnc.equals(li,k,vpool=pool,encoding=EncType.seqcounter).clauses)
  for y in choices():
   if any(Q[p]==0 for p in combinations(y,2)): continue
   b=mask(y)
   if any((m&b).bit_count()+(j in y)>2 for j,m in enumerate(A)):continue
   for rep in range(1+int(len(y)==2 and Q[y]>1)):
    i=pool.id();cols[i]=y
    if rep: sa.add_clause([-i,i-1])
    for x in y:
     for z in y:
      if x<z:by[x,z].append(i)
    for p in combinations(y,3):class3[p].append(i)
  for li in class3.values():
   for i,j in combinations(li,2):sa.add_clause([-i,-j])
  for i,j in Q:
   if i==j:continue
   exact(by[i,j],Q[i,j])
  sa.conf_budget(60000)
  win=sa.solve_limited()
  print(t,win,len(cols),sa.accum_stats(),flush=True)
  if not win:return
  chosen=[cols[i] for i in sa.get_model() if i in cols]
  assert len(chosen)==75
  for (i,j),v in Q.items():
   assert sum(i in c and j in c for c in chosen)==v
  assert all(len(set(x)&set(y))<=2 for x,y in combinations(chosen,2))
  json.dump(chosen,open('int-'+str(t)+'.json','w'))
if __name__=='__main__':
 for a in sys.argv[1:]:run(int(a))
