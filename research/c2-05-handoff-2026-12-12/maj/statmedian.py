import itertools,sys,time
from pysat.solvers import Solver
from pysat.formula import IDPool
def sets(x):
 s=x
 while True:
  yield s
  if not s:break
  s=(s-1)&x
def bits(x):
 while x:
  yield (x&-x).bit_length()-1
  x &= x-1
def test(n,d,weak=False):
 t=time.time(); U=(1<<n)-1; P=IDPool()
 def f(i,x):
  a=x&~(1<<i);b=U^a^(1<<i)
  return P.id((i,a)) if a<b else -P.id((i,b))
 with Solver(name='cadical195') as s:
  add=s.add_clause
  for i in range(n):
   V=U^(1<<i)
   for x in sets(V):
    if x.bit_count()<d:add([-f(i,x)])
    for j in bits(V^x):add([-f(i,x),f(i,x|(1<<j))])
  add([f(0,(2<<d)-2)])
  for x in sets(U):
   for y in sets(U^x):
    if x>y:continue
    z=U^x^y
    if weak and y>z:continue
    clause=[f(i,x)for i in bits(x)]+[f(i,y)for i in bits(y)]
    for i in bits(z):
     if weak:clause.append(f(i,z))
     else:
      b=P.id();clause.append(b);add([-b,-f(i,x)]);add([-b,-f(i,y)])
    add(clause)
  print(n,d,weak,s.nof_vars(),s.nof_clauses(),flush=True)
  r=s.solve()
  print(n,d,r,s.accum_stats(),round(time.time()-t,2),flush=True)
  if r:
   model=set(s.get_model())
   for i in range(n):
    V=U^(1<<i)
    print(i,[tuple(bits(x))for x in sets(V)if f(i,x)in model and not any(f(i,x^(1<<j)) in model for j in bits(x))])
   return True
for n in range(3,int(sys.argv[1])+1):
 for d in range(1,n//2+1):
  if test(n,d,len(sys.argv)>2):sys.exit(0)
