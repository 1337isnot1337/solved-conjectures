from itertools import product
from time import time
from pysat.solvers import Solver
from pysat.formula import IDPool
def solve(n,kind=0):
 S=Solver(name='cadical195');V=IDPool();Z=range(n)
 p=time(); mode=['self-dual','monotone','monotone ties'][kind]
 def X(i,A):return V.id((i,A&~(1<<i)))
 def F(i,l,x):return V.id((i,l,x[:i]+x[i+1:]))
 if kind==0:
  for i in Z:
   for m in range(1<<n):
    if m>>i&1:continue
    a,b=X(i,m),X(i,(1<<n)-1-m)
    S.add_clause([a,b]);S.add_clause([-a,-b])
    for j in Z:
     if j!=i and not m>>j&1:S.add_clause([-a,X(i,m|1<<j)])
  for x in product(range(3),repeat=n):
   A=sum(1<<i for i in Z if x[i]==0);B=sum(1<<i for i in Z if x[i]==2)
   S.add_clause([X(i,A) for i in Z if x[i]==0]+[X(i,B) for i in Z if x[i]==2]+[V.id(('m',i,A,B)) for i in Z if x[i]==1])
   for i in Z:
    if x[i]==1:
     c=V.id(('m',i,A,B))
     S.add_clause([-c,-X(i,A)]);S.add_clause([-c,-X(i,B)])
 else:
  for x in product(range(3),repeat=n):
   eq=[]
   for i,v in enumerate(x):
    a,b=F(i,1,x),F(i,2,x)
    c=V.id(('e',i,x))
    S.add_clause([-b,a]);eq.append(c)
    if v==0:S.add_clause([-c,-a])
    if v==1:S.add_clause([-c,a]);S.add_clause([-c,-b])
    if v==2:S.add_clause([-c,b])
    if v==0:
     for j in Z:
      if i==j or x[j]==2: continue
      y=x[:j]+(x[j]+1,)+x[j+1:]
      S.add_clause([-a,F(i,1,y)]);S.add_clause([-b,F(i,2,y)])
     if kind==2:
      S.add_clause([-a,F(i,1,tuple(min(t,1) for t in x))])
      S.add_clause([b,-F(i,2,tuple(max(t,1) for t in x))])
   S.add_clause(eq)
 S.conf_budget(50000)
 ans=S.solve_limited()
 print(n,mode,ans,time()-p,S.nof_vars(),S.accum_stats(),flush=True)
 if ans:
  A=set(S.get_model())
  open('hat-model%d-%d'%(kind,n),'w').write('\n'.join(repr(V.obj(j)) for j in sorted(A) if j>0))
for n in range(3,9):
 for k in ([0,2,1] if n<=5 else [0]):solve(n,k)
