from itertools import combinations, permutations
import z3 as z
from sys import argv

u=z.Real("s")
pts=(1,2,4,8)
s=z.SolverFor("QF_LRA")
s.add(u>=2,7*u<=24)
def make(name):
 w=[z.Real(name+str(i)) for i in range(16)]
 s.add(w[0]==0)
 def c(x,A):return w[A+x]-w[A]
 for i,x in enumerate(pts):
  s.add(w[x]>=0)
  for y in pts[:i]:
   for a in range(16):
    if not a&(x|y):s.add(c(x,a+y)>=c(x,a))
  for y in pts[i+1:]:s.add(w[x]>=w[y])
 return w,c

def orders(mask):
 for f in permutations(pts):
  q=[0]*8
  for pos,x in zip(mask,f):q[pos]=x
  if any(q[i]>q[i+1] and q[i+1]>0 for i in (1,3,6)):continue
  yield q

def fail(q,c,a):
 g,b,d,x,y,i,r,h=q
 Z=g+b+d
 F=Z+x+y
 bad=[]
 if a=='outer':bad.extend([c(b,g)>30,c(d,g)>30])
 for t in (x,y):bad.extend([c(t,g)>22,c(t,Z)>22+u])
 bad.extend([c(i,g)>12,c(i,Z)>12+u,c(i,F)>20+u])
 for t in (r,h):bad.extend([c(t,g)>12-u,c(t,Z)>12,c(t,F)>20,c(t,F+i)>30])
 return z.Or(*bad)
def cm(m):return tuple(i for i in range(8) if i not in m)
masks=[M for M in combinations(range(8),4) if all(not(i in M and i+1 not in M) for i in (1,3,6))]
w,c=make('o')
s.add(w[15]<14+2*u)
ok=[]
for M in masks:
 s.push()
 for q in orders(M):s.add(fail(q,c,'outer'))
 if s.check()==z.unsat:ok.append(M)
 s.pop()
print(len(masks),len(ok),ok,flush=True)
s=z.SolverFor("QF_LRA")
s.add(u>=2,7*u<=24)
v,f=make('q')
s.add(v[15]<=60)
for x in pts:s.add(z.Or(f(x,15-x)>22+u,z.And(*[f(x,g)>22 for g in pts if x!=g])))
for M in ok:
 for q in orders(cm(M)):s.add(fail(q,f,'inner'))
r=s.check()
print(r,flush=True)
if r==z.sat:
 m=s.model()
 print(m[u], [str(m[x]) for x in v],flush=True)
