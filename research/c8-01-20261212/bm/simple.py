from core import *
from flint import fmpq as F
@lru_cache(None)
def z(n):
 if not n:return F(1)
 return z(n-1)*16*n*n/(16*n*n-1)
def d(m,t=0,b=lambda i:Q(B(i))*z(i)):
 A=[i+t for i in range(m)]
 H=[[b(i+j) for j in range(m)] for i in A]
 for i in range(m):
  for k in range(i+1,m):
   for j in range(i+1,m):
    n=H[k][j]*H[i][i]-H[i][j]*H[k][i]
    H[k][j]=n//H[i-1][i-1] if i else n
 return H[-1][-1](Q(x+1))
for m in range(2,9):
 for t in [0,1,3,10]:
  y=d(m,t)
  print(m,t,min(y)>0,[i for i,h in enumerate(y) if h<0][:8],flush=True)
