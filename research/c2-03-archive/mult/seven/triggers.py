from itertools import combinations
import sys
import z3 as z
mode=sys.argv[1]
pts=[1<<i for i in range(7)]
V=sum(pts)
w=[z.Real('a%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0, w[V]<=126)
def cost(x,A):
 return w[A+x]-w[A]
for x in pts:
 s.add(w[x]>=0)
 for y in pts:
  if x<y:
   for a in range(V+1):
    if not a&(x|y):s.add(cost(x,a+y)>=cost(x,a))

for i,x in enumerate(pts):
 s.add(w[x]<=18)
 for y in pts[i+1:]:
  s.add(w[x]>=w[y],z.Implies(w[x]==w[y],w[V-x]<=w[V-y]))
  s.add(z.Or(*[cost(t,x+y)>36 for t in pts if t not in (x,y)]))
print(s.check(),flush=True)
if str(s.check())=='sat':print([str(s.model()[x]) for x in w])
