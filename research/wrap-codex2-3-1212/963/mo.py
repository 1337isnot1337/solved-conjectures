from itertools import combinations
from random import sample
from real import cost
for k in range(2,7):
 m=(1<<(k-1))+1
 for n in [m,m+2,m+7,2*m,3*m,5*m]:
  A=range(1,2*n,2)
  it=combinations(A,m) if m==3 or n<=m+4 and m<=8 else (sorted(sample(A,m)) for i in range(150))
  for P in it:
   z=cost(P,k)
   if z:print('fail',k,n,P,z,flush=True);break
  else:print('pass',k,n,flush=True);continue
  break
