from blow import *
def sat(q):
 n=6*q;C=range(6);V=range(n)
 I=IDPool();s=Solver(name='cadical195');cl=s.add_clause
 def v(i,j,c):return I.id((min(i,j),max(i,j),c))
 def p(i,j,a,b):return I.id((i,j,min(a,b),max(a,b)))
 for i in V:
  cl([v(0,i,i//q)])
  for j in range(i+1):
   cl([v(i,j,c) for c in C])
   for a,b in combinations(C,2):cl([-v(i,j,a),-v(i,j,b)])
 for x,c in product(V,C):
  w=[v(x,y,c) for y in V]
  for t in combinations(w,q+1):cl([-u for u in t])
  for t in combinations(w,n+1-q):cl(list(t))
 for x,y in combinations(V,2):
  for z in V:
   for a,b in permutations(C,2):cl([-v(x,z,a),-v(y,z,b),p(x,y,a,b)])
  for m in partitions(tuple(C)):cl([-p(x,y,*k)for k in m])
 if q==2:
  for i in [2,4,6,8,10]:
   for a,b in combinations(C,2):cl([-v(1,i,b),-v(1,i+1,a)])
  for a in range(2,6):cl([-v(1,1,a)])
 print('q',q,s.nof_vars(),s.nof_clauses(),flush=True)
 start=time();s.conf_budget(300000)
 y=s.solve_limited();print('out',q,y,'t',time()-start,s.accum_stats(),flush=True)
 if y:
  t=set(s.get_model())
  A=[[next(a for a in C if v(i,j,a) in t)for j in V] for i in V]
  for r in A:print(*r)
  for i,j in combinations(V,2):
   assert all(len({A[x][z]for x in (i,j)for z in Z})<6 for Z in combinations(V,3))
 s.delete()
for q in [1,2]:sat(q)
