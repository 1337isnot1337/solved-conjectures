from core import *
from flint import fmpq as F,fmpq_mpoly_ctx
from itertools import accumulate,product,combinations,permutations
from math import factorial
@lru_cache(None)
def sn(n):
 return (sn(n-1)*F(16*n*n-1,16*n*n)) if n else F(1)
def mixd(m,rows,cols,reverse=False,ss=sn):
 ctx=fmpq_mpoly_ctx.get([f'x{i}' for i in range(m)])
 Z=list(accumulate(ctx.gens()))
 if reverse:Z=Z[::-1]
 W={(l,k):z**k*ss(k) for l,z in enumerate(Z) for k in {i+j for i in rows for j in cols}}
 perms=list(permutations(range(m)))
 ans=ctx.constant(0)
 for a in perms:
  coeff=(-1)**sum(i>j for i,j in combinations(a,2))
  for b in perms:
   v=coeff*((-1)**sum(i>j for i,j in combinations(b,2)))
   for j,(x,y) in enumerate(zip(a,b)):v*=W[j,rows[x]+cols[y]]
   ans+=v
 return ans
if __name__=='__main__':
 for m in range(2,6):
  for a in range(7):
   d=mixd(m,list(range(a,a+m)),list(range(m)))
   neg=[(p,str(c)) for p,c in d.terms() if c<0]
   print(m,a,len(d),len(neg),neg[:1],flush=True)
   if neg:break
