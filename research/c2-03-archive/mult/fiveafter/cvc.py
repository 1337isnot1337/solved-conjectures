from itertools import combinations
import sys
import cvc5.pythonic as z
mode=sys.argv[1]
p=[1<<i for i in range(7)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.set("produce-proofs","true")
s.set("check-proofs","true")
s.add(w[0]==0,w[V]<=90)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for a in range(V+1):
   if not a&(x|y):s.add(w[a+x]+w[a+y]<=w[a]+w[a+x+y])
P=35
T=18
D=30
s.add(w[1]>=w[2],w[2]>=w[4])
for x in p[:3]:
 s.add(c(x,7-x)>T)
for x in p[3:]:
 s.add(c(x,7)<=20)
def arc(F,x):
 return z.Or(*[c(y,F+x)>D for y in p if not y&(F+x)])
s.add(w[7]<30)
for x in p[3:]:s.add(arc(7,x))
s.add(c(16,15)>D)
if mode=="p":s.add(c(32,23)>D,c(64,V-64)<12)
else:s.add(c(8,23)>D,c(64,39)>D)
for pair in combinations(p,2):
 a=sum(pair)
 left=[x for x in p if x not in pair]
 high=z.Or(*[c(x,a)>P for x in left])
 bad=[high]
 for x in left:
  F=a+x
  bad.append(z.And(c(x,a)>T,w[F]<30,*[arc(F,t) for t in left if t!=x]))
 for x,y in combinations(left,2):
  F=a+x+y
  bad.append(z.And(c(x,a)>T,c(y,a)>T,z.Or(*[c(i,F)>D for i in left if i not in (x,y)])))
 for Y in combinations(left,3):
  bad.append(z.And(*[c(y,a)>T for y in Y]))
 s.add(z.Or(*bad))
 for Y in combinations(left,3):
  s.add(z.Or(high, *[c(y,a)>18 for y in Y], *[c(y,V-sum(Y))>30 for y in Y]))
r=s.check()
print(mode,r,flush=True)
if r==z.sat:
 m=s.model()
 print([str(m[x]) for x in w])
