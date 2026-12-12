from itertools import combinations
import sys
import z3 as z
p=[1<<i for i in range(7)]
V=sum(p)
idx=[1<<i for i in range(7)]
s=z.SolverFor("QF_LRA")
w=[z.Real("w%d"%i) for i in range(V+1)]
s.add(w[V]<60,w[0]==0)
triggers={}
for x in p:
 for S in range(V+1):
  if S&x:continue
  s.add(w[S+x]>=w[S])
  n=S.bit_count()
  for t in ([12,20] if n==2 else [22] if n==4 else []):
   q=triggers[S,x,t]=z.Bool(f"q{S}_{x}_{t}")
   sup=V-x-S
   while True:
    s.add(z.Implies(q,w[S+x+sup]-w[S+sup]>=t))
    if not sup:break
    sup=(sup-1)&(V-x-S)
   if t==20:s.add(z.Implies(q,triggers[S,x,12]))
for A in combinations(p,2):
 a=sum(A)
 left=[x for x in p if x not in A]
 for Y in combinations(left,3):
  F=V-sum(Y)
  s.add(z.Or(*[triggers[a,x,20] for x in left],*[triggers[a,y,12] for y in Y],*[triggers[F,y,22] for y in Y]))
for i in p[2:]:
 s.add(z.Not(triggers[3,i,20]))
for i,x in enumerate(p[2:]):
 for y in p[3+i:]:
  s.add(z.Implies(triggers[3,y,12],triggers[3,x,12]))
print("started",flush=True)
r=s.check()
print(r,flush=True)
if r==z.sat:
 m=s.model()
 print([key for key,x in triggers.items() if m[x]])
 print([str(m[x]) for x in w])
