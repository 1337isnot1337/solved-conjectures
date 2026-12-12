from itertools import combinations
import z3 as z
for n in (4,5):
 V=(1<<n)-1
 pts=[1<<i for i in range(n)]
 w=[z.Real('w%d'%i) for i in range(V+1)]
 s=z.Optimize()
 s.add(w[0]==0,w[V]<=6)
 for i in pts:
  s.add(w[i]>=0)
  for j in pts:
   if i<j:
    for a in range(V+1):
     if not a&(i|j):s.add(w[a+i]+w[a+j]<=w[a]+w[a+i+j])
 for Y in combinations(pts,3):
  A=V-sum(Y)
  bad=[w[A+i]-w[A]>2 for i in Y]
  if 1 in Y:
   bad.extend([w[A+1+i]-w[A+1]>3 for i in Y if i!=1])
  s.add(z.Or(*bad))
 mi=s.minimize(w[V])
 print(n,s.check())
 if str(s.check())=='sat':
  m=s.model()
  print(mi.lower(),[str(m[x]) for x in w])
