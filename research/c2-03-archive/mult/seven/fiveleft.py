from itertools import combinations as C
import z3 as z
import sys
N=7
V=(1<<N)-1
p=[1<<i for i in range(N)]
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]==60)
a=int(sys.argv[1])
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for t in range(V+1):
   if not t&(x|y):s.add(w[t+x]+w[t+y]<=w[t]+w[t+x+y])
 A=sum(p[:i])
 for y in p[i+1:]:
  s.add(w[A+x]>=w[A+y],z.Implies(w[A+x]==w[A+y],w[V-x]<=w[V-y]))
for Z in C(p,2):
 A=sum(Z)
 left=[x for x in p if x not in Z]
 for Y in C(left,3):
  F=V-sum(Y)
  bad=[w[A+x]-w[A]>a for x in left]
  for y in Y:bad.extend([w[A+y]-w[A]>12,w[F+y]-w[F]>42-a])
  s.add(z.Or(*bad))
r=s.check()
print(a,r,flush=True)
if r==z.sat:
 m=s.model()
 print([str(m[x]) for x in w])
