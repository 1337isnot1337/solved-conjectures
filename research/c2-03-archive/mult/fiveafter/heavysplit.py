from itertools import combinations
import sys
import z3 as z
mode=int(sys.argv[1])
p=[1<<i for i in range(7)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<=60)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for a in range(V+1):
   if not a&(x|y):s.add(c(x,a+y)>=c(x,a))
 a=sum(p[:i])
 for y in p[i+1:4 if i<4 else 7]:
  s.add(w[a+x]>=w[a+y],z.Implies(w[a+x]==w[a+y],w[V-x]<=w[V-y]))
u=z.Real('s')
s.add(u>=3,u<=5)
mode=15-u
s.add(w[15]>40)
for X in combinations(p,4):s.add(w[sum(X)]<=w[15])
if sys.argv[1]=="0":
 s.add(c(16,15)<=15)
 for t in p[:4]:
  s.add(z.Or(c(t,15-t)>15+2*u,z.And(*[c(t,g)>15+u for g in p[:4] if g!=t])))
else:
 s.add(c(16,15)>15)
 s.add(w[31]>55)

for X in combinations(p,2):s.add(w[sum(X)]<=30)
for X in combinations(p,3):s.add(w[sum(X)]<=42)
for g in p:
 for b,d in combinations([x for x in p if x!=g],2):
  G=g+b+d
  left=[x for x in p if not x&G]
  for t in left:
   A=G+t
   for i in left:
    if t==i:continue
    bad=[c(b,g)>30,c(d,g)>30,c(t,g)>30-mode,c(t,G)>30+u-mode,c(i,g)>15,c(i,G)>15+u,c(i,A)>15+mode+u]
    for y in left:
     if y in (t,i):continue
     bad.extend([c(y,g)>15-u,c(y,G)>15,c(y,A)>15+mode,c(y,A+i)>30])
    s.add(z.Or(*bad))
r=s.check()
print(mode,r,flush=True)
if r==z.sat:
 m=s.model()
 print(str(m[u]))
 print([str(m[x]) for x in w])
