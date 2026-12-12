from itertools import combinations
import z3 as z
p=[1<<i for i in range(6)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
u=z.Real('s')
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<48+u,u>=2,7*u<=24)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0,w[x]<=12-u)
 for y in p[:i]:
  for a in range(V+1):
   if not a&(x|y):s.add(c(x,a+y)>=c(x,a))
 a=sum(p[:i])
 for y in p[i+1:]:
  s.add(w[a+x]>=w[a+y],z.Implies(w[a+x]==w[a+y],w[V-x]<=w[V-y]))
for x in p:
 for B in combinations([v for v in p if v!=x],2):
  F=x+sum(B)
  for i in p:
   if i&F:continue
   bad=[c(y,x)>22+u for y in B]
   bad.extend([c(i,x)>12+u,c(i,F)>20+u])
   for y in p:
    if y&(F+i):continue
    bad.extend([c(y,x)>12,c(y,F)>20,c(y,F+i)>30])
   s.add(z.Or(*bad))
r=s.check()
print(r,flush=True)
if r==z.sat:
 m=s.model()
 print(m[u], [str(m[x]) for x in w],flush=True)
