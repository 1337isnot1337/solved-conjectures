from itertools import combinations,permutations
import sys,time
from z3 import *
r=int(sys.argv[1])
V=(1<<r)-1
types=sys.argv[2]
s=SolverFor("QF_LRA")
s.set(timeout=90000)
pts=[1<<i for i in range(r)]
W=[Real("w"+str(i)) for i in range(V+1)]
s.add(W[0]==0,W[V]==1)
for a in pts:
 s.add(W[a]>=0)
 for b in pts:
  if b<=a:continue
  x=V^a^b
  while True:
   s.add(W[x+a+b]+W[x]>=W[x+a]+W[x+b])
   if x==0:break
   x=(x-1)&(V^a^b)
# use permutation ordering by max full increments breaking ties via singleton
for a,b in zip(pts,pts[1:]):
 s.add(W[V-a]<=W[V-b],Implies(W[V-a]==W[V-b],W[a]>=W[b]))
def inc(y, X):return W[y+X]-W[X]
def cond(f,t):return f>t
if types[0]=='3':
 t1=Q(1,r-1);t3=Q(1,r-3)
 for z in pts:
  for rest in combinations([x for x in pts if x!=z],2):
   Z=z+sum(rest)
   L=[x for x in pts if not Z&x]
   for P in combinations(L,2):
    if r==6:
     F=V-sum(P)
     s.add(Or([2*inc(x,z)>1 for x in rest]+[inc(x,Z)>t3 for x in L]+[inc(x,z)>t1 for x in P]+[2*inc(x,F)>1 for x in P]))
elif types[0]=='2':
 a=RealVal(sys.argv[3]) if len(sys.argv)>3 else Q(3,8)
 b=1+Q(1,r-2)-Q(1,2)-a
 for z1,z2 in combinations(pts,2):
  Z=z1+z2
  rest=[x for x in pts if not Z&x]
  for x in rest:
   s.add(Or([inc(x,Z)>a]+[inc(y,Z)>Q(1,r-2) for y in rest if y!=x]+[inc(y,Z+x)>b for y in rest if y!=x]))
print(len(s.assertions()),time.process_time(),flush=True)
v=s.check()
print(v,s.reason_unknown(),time.process_time(),flush=True)
if v==sat:
 m=s.model()
 for k in range(1,r):
  print(' '.join(''.join(str(i.bit_length()) for i in A)+':'+str(m[W[sum(A)]]) for A in combinations(pts,k)))
