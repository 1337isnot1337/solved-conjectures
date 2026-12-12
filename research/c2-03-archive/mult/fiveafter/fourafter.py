from itertools import permutations,combinations
import sys
import z3 as z
p=[1,2,4,8]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(16)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<=60)
def c(x,A):return w[A+x]-w[A]
u=z.Real("s")
s.add(u>=3,u<=5)
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for a in range(V+1):
   if not a&(x|y):s.add(c(x,a+y)>=c(x,a))
 s.add(z.Or(c(x,V-x)>15+2*u,z.And(*[c(x,g)>15+u for g in p if g!=x])))
 for y in p[i+1:]:s.add(w[x]>=w[y])
orders=set()
for order in permutations(p+[0,0,0]):
 if order in orders:continue
 orders.add(order)
 g,b,d,t,i,a,h=order
 if not b<=d or not a<=h:continue
 if order[:3].count(0)==2 and t!=0:continue
 G=g+b+d
 F=G+t
 bad=[c(t,g)>15+u,c(t,G)>15+2*u,c(i,g)>15,c(i,G)>15+u,c(i,F)>30]
 for y in (a,h):
  bad.extend([c(y,g)>15-u,c(y,G)>15,c(y,F)>30-u,c(y,F+i)>30])
 s.add(z.Or(*bad))
r=s.check()
print(r,flush=True)
if r==z.sat:
 m=s.model()
 print(str(m[u]))
 print([str(m[x]) for x in w])
