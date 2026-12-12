from itertools import combinations
import sys
import z3 as z
mode=sys.argv[1]
p=[1<<i for i in range(7)]
V=sum(p)
w=[z.Real('w%d'%i) for i in range(V+1)]
s=z.SolverFor("QF_LRA")
s.add(w[0]==0,w[V]<=420)
def c(x,A):return w[A+x]-w[A]
for i,x in enumerate(p):
 s.add(w[x]>=0)
 for y in p[:i]:
  for t in range(V+1):
   if not t&(x|y):s.add(c(x,t+y)>=c(x,t))
A=3
P=140
T=84
D=294-P
s.add(w[1]>=w[2])
for i,x in enumerate(p[2:]):
 s.add(c(x,A)<=P)
 for y in p[i+3:]:
  s.add(c(x,A)>=c(y,A),z.Implies(c(x,A)==c(y,A),w[V-x]<=w[V-y]))
j=int(mode)
for k,x in enumerate(p[2:]):
 if k<j:s.add(c(x,A)>T)
 elif j<3:s.add(c(x,A)<=T)
if j==1:s.add(w[7]<=420-2*D)
if j==2:s.add(w[15]<420-D)
for pair in combinations(p,2):
 a=sum(pair)
 left=[x for x in p if x not in pair]
 high=z.Or(*[c(x,a)>P for x in left])
 s.add(z.Or(high,w[a]>=w[A]))
 for Y in combinations(left,3):
  F=V-sum(Y)
  s.add(z.Or(high,*[c(y,a)>T for y in Y],*[c(y,F)>D for y in Y]))
r=s.check()
print(mode,r,flush=True)
if r==z.sat:
 m=s.model()
 print([str(m[x]) for x in w])
