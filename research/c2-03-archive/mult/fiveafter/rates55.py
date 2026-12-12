from itertools import combinations
import sys
import z3 as z
# scale 10, rates=1
mode=sys.argv[1]
n={'0':5,'1':6,'2':7,'3':7,'4':7}[mode[0]]
p=[1<<i for i in range(n)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<=10)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0)
 s.add(c(x,V-x)<=z.RealVal("11/2"))
 for y in p[:i]:
  for t in range(V+1):
   if not t&(x|y):s.add(c(x,t+y)>=c(x,t))
 if n<=6:s.add(w[x]<=2)
 if mode[0] in ('0','1','2'):
  A=sum(p[:i])
  for y in p[i+1:]:
   s.add(c(x,A)>=c(y,A))
def conditions(A):
 left=[x for x in p if not x&A]
 for t in left:
  for x in left:
   if x==t:continue
   bad=[c(t,A)>4,c(x,A)>3,c(x,A+t)>4]
   for y in left:
    if y==t or y==x:continue
    bad.extend([c(y,A)>2,c(y,A+t)>3,c(y,A+t+x)>4])
   s.add(z.Or(*bad))
if n==5:conditions(0)
if n==6:
 for y in p:conditions(y)
if n==7:
 for x,y in combinations(p,2):conditions(x+y)
if mode[0]=='3':
 s.add(w[1]>=w[2])
 for x in p[2:]:s.add(c(x,3)<=2)
if mode[0]=='4':
 s.add(w[1]>=w[2])
 for x in p[2:]:s.add(c(x,3)<=4)
 for x in p[3:]:s.add(c(x,7)<=2)
 s.add(c(4,3)>2)
r=s.check()
print(mode,r,flush=True)
if r==z.sat:
 m=s.model()
 print([str(m[x]) for x in w])
