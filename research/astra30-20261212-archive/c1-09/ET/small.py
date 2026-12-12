from itertools import combinations,permutations,product
from pysat.solvers import Solver
from pysat.formula import IDPool
from time import time
import json
B = {tuple(map(int,s)) for s in '012 013 014 023 025 045 124 125 135 234'.split()}
def build(n=12,d=2,pre=5,loops=True):
 S=Solver(name='cadical195'); p=IDPool();V=range(n);C=range(6)
 def f(i,j,c):return p.id((min(i,j),max(i,j),c))
 def exact(l,t):
  for a in combinations(l,t+1):S.add_clause([-x for x in a])
  for a in combinations(l,len(l)-t+1):S.add_clause(list(a))
 for i in V:
  for j in range(i+int(not loops),n):exact([f(i,j,c)for c in C],1)
  for c in C:exact([f(i,j,c)for j in V if i!=j or loops],d)
 for i,j,k in combinations(V,3):
  for a,b,c in permutations(C,3):
   if tuple(sorted((a,b,c))) not in B:S.add_clause([-f(i,j,a),-f(i,k,b),-f(j,k,c)])
 for j in range(pre,n-1):
  prefix=[]
  for i in range(pre):
   for a,b in combinations(C,2):S.add_clause(prefix+[-f(i,j,b),-f(i,j+1,a)])
   t=p.id()
   for a in C:S.add_clause(prefix+[-f(i,j,a),-f(i,j+1,a),t])
   prefix=[-t]
 return S,f
if __name__=='__main__':
 Z=open('O5.dat','rb').read();S,f=build();start=time()
 D={}
 for m in [4896,5041,4864,4591,4873,5220,4589,4907,4590,4749,5052,5075,4880,4872,5066,4741]:
  z=Z[10*m:10*m+10];S.conf_budget(300000)
  b=S.solve_limited(assumptions=[f(i,j,z[j*(j-1)//2+i])for j in range(5)for i in range(j)])
  print(m,b,round(time()-start,1),S.accum_stats()['conflicts'],flush=True)
  if b:
   L=set(S.get_model());G=[[next(c for c in range(6) if f(i,j,c)in L)for j in range(12)]for i in range(12)]
   D[m]=G;json.dump(D,open('samples.json','w'))
 S.delete()
