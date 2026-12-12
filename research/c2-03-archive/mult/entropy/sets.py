import z3 as z
from itertools import combinations
from time import process_time
for n in range(4,10):
 m=n+1
 s=z.Solver()
 s.set(timeout=30000)
 X=[[z.Bool(f"a{i}_{j}") for j in range(n)] for i in range(m)]
 for M in X,list(zip(*X)):
  vals=[z.Sum([z.If(a,1<<k,0) for k,a in enumerate(row)]) for row in M]
  for a,b in zip(vals,vals[1:]):s.add(a<=b)
 for k in range(1,m+1):
  for J in combinations(range(m),k):
   F=[(z.And([X[i][j] for i in J]),1) for j in range(n)]
   s.add(z.Not(z.PbEq(F,k-1)))
 r=s.check();print(n,r,process_time(),flush=True)
 if r==z.sat:
  mo=s.model()
  print([''.join('1' if z.is_true(mo[a]) else '0' for a in row) for row in X],flush=True)
  break
