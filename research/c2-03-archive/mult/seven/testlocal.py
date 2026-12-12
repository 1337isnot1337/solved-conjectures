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
A=3
s.add(w[A]>14)
if mode=='path':
 s.add(cost(8,7)>45,cost(16,11)>45)
if mode=='disjoint':
 s.add(cost(8,7)>45,cost(4,11)>45,cost(32,19)>45)
if mode!='pair':
 for x in pts[2:]:
  s.add(z.Or(*[cost(y,A+x)>45 for y in pts[2:] if x!=y]))
for p in (pts[:2], pts[2:] if mode in ('pair','full') else []):
 for i,x in enumerate(p):
  a=sum(p[:i])
  for y in p[i+1:]:
   s.add(cost(x,a)>=cost(y,a),z.Implies(w[x]==w[y],w[V-x]<=w[V-y]) if i==0 else True)
for Z in combinations(pts,3):
 a=sum(Z)
 left=[x for x in pts if x not in Z]
 admiss=[cost(x,a)>45 for x in left]
 for X in combinations(left,2):
  b=V-sum(X)
  s.add(z.Or(*admiss,*[cost(x,a)>39 for x in X],*[cost(x,b)>57 for x in X]))
print(mode,s.check(),flush=True)
if str(s.check())=='sat':
 m=s.model()
 print([str(m[x]) for x in w])
