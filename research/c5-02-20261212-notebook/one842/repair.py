from itertools import combinations
from pysat.solvers import Solver
from pysat.formula import IDPool
def attempt(k,restrict=True):
 p=IDPool()
 K=range(k)
 r=lambda t,i:p.id(('r',t,i))
 a=lambda s,i,j:p.id(('a',s,i,j))
 with Solver(name='cadical195') as solver:
  C=lambda *args:solver.add_clause(args)
  C(r(0,0))
  if restrict:
   # initial edge cannot be recreated
   for t in K:
    if t==0:continue
    for j in K:
     if j!=0:C(-r(0,j),-a(t,0,j))
  for j in K:
   for i,l in combinations([i for i in K if i!=j],2):
    for t in K:
     for u in K:
      if u==t:continue
      for s in K:
       if s!=t:C(-r(t,j),-a(s,i,j),-a(u,l,j))
  for s in K:
   for i in K:
    H=[]
    for b in range(1,k):
     for J in combinations([j for j in K if j!=i],b):
      for T in combinations([t for t in K if t!=s],k-b):
       w=p.id(('h',s,i,J,T))
       for j in J:
        C(-w,a(s,i,j))
        for t in T:C(-w,r(t,j))
       H.append(w)
    C(-r(s,i),*H)
    for j in K:
     if i!=j:C(-a(s,i,j),r(s,i))
  if solver.solve():
   model=[p.obj(v)for v in solver.get_model() if v>0 and p.obj(v)[0]!='h']
   print(k,model,flush=True)
  else:print(k,'no',flush=True)
for k in [2,3,4,5,6]:attempt(k)
