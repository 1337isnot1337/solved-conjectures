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
F=7
s.add(cost(4,3)>36, w[F]<=42, w[1]>=w[2])
if mode=='path':
 s.add(cost(16,F+8)>42,cost(32,F+16)>42)
if mode=='disjoint':
 s.add(cost(16,F+8)>42,cost(8,F+16)>42,cost(64,F+32)>42)
def arc(A,x):
 return z.Or(*[cost(y,A+x)>42 for y in pts if not y&(A+x)])
for x in pts[3:]:
 s.add(arc(F,x))
for x,y in combinations(pts,2):
 B=x+y
 opts=[]
 for v in pts:
  if v&B:continue
  F=B+v
  opts.extend([cost(v,B)>57,z.And(cost(v,B)>36,w[F]<=42,*[arc(F,t) for t in pts if not t&F],*[cost(t,B)<=36 for t in pts if not t&F])])
 s.add(z.Or(*opts))
print(mode,s.check(),flush=True)
if str(s.check())=='sat':print([str(s.model()[x]) for x in w])
