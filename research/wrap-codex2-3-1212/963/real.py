from itertools import combinations
from math import gcd
from random import seed,sample
seed(1)
def cost(P,k):
 M=1<<(k+1)
 best=(M,None)
 for x in reversed(P):
  for t in range(1,M*x//2+1):
   D=M*x
   if (t&M-1)==0:continue
   h=D//2;s=0
   for i in range(k+1):
    v=min(abs((a*t)%D-h) for a in P)>>i
    s+=v;t*=2
    if s>=best[0]*x:break
   if s<x:return None
   if s<best[0]*x:best=(s/x,(t>>(i+1),x,s))
 return best
if __name__=='__main__':
 for k in range(2,6):
  m=1<<k
  for n in [m,m+2,m+6,2*m,3*m]:
   if m==4 or n<m+4 and m<=8:it=combinations(range(1,n+1),m)
   else:it=[sorted(sample(range(1,n+1),m)) for i in range(250)]
   for P in it:
    bad=cost(P,k)
    if bad:print('fail',k,n,P,bad,flush=True);break
   else:print('pass',k,n,flush=True);continue
   break
