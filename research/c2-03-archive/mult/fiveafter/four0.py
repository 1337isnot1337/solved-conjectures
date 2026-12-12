from itertools import combinations
import sys
import z3 as z
mode=sys.argv[1]
p=[1<<i for i in range(7)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<=60)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for t in range(V+1):
   if not t&(x|y):s.add(c(x,t+y)>=c(x,t))
A=3
P=24
T=12
D=42-P
s.add(w[1]>=w[2])
for x in p[2:]:
 s.add(c(x,A)<=P)
def arc(F,x):
 return z.Or(*[c(y,F+x)>D for y in p if not y&(F+x)])
j=int(mode[0])
for k,x in enumerate(p[2:]):
 if k<j:s.add(c(x,A)>T)
 elif j<3:s.add(c(x,A)<=T)
if j==0:
 s.add(w[A]<6)
 for i,x in enumerate(p[2:]):
  for y in p[i+3:]:s.add(c(x,A)>=c(y,A))
if j==1:
 s.add(w[7]<60-2*D)
 for x in p[3:]:s.add(arc(7,x))
 s.add(c(16,15)>D)
 if mode=='1p':s.add(c(32,23)>D)
 else:s.add(c(8,23)>D,c(64,39)>D)
if j==2:s.add(w[15]<60-D,c(16,15)>D,w[4]>=w[8],w[32]>=w[64])
if j==3:s.add(w[4]>=w[8],w[8]>=w[16],w[32]>=w[64])
for pair in combinations(p,2):
 a=sum(pair)
 left=[x for x in p if x not in pair]
 high=z.Or(*[c(x,a)>P for x in left])
 s.add(z.Or(high,w[a]<=w[A]))
 bad=[high,z.And(w[a]<6,*[z.Or(*[c(y,a+x+t)>D for y in left if y not in (x,t)]) for x,t in combinations(left,2)])]
 for x in left:
  F=a+x
  bad.append(z.And(c(x,a)>T,w[F]<60-2*D,*[arc(F,t) for t in left if t!=x]))
 for x,y in combinations(left,2):
  F=a+x+y
  bad.append(z.And(c(x,a)>T,c(y,a)>T,z.Or(*[c(i,F)>D for i in left if i not in (x,y)])))
 for Y in combinations(left,3):
  bad.append(z.And(*[c(y,a)>T for y in Y]))
 s.add(z.Or(*bad))
r=s.check()
print(mode,r,flush=True)
if r==z.sat:
 m=s.model()
 print([str(m[x]) for x in w])
