from itertools import combinations
from math import gcd
from random import sample,seed
seed(42)
def dyn(n,p,k):
 h=n//2
 f=[min(abs(2*(x*t%n)-n) for x in p) for t in range(h+1)]
 ds=f[:];seq=[]
 for _ in range(k-1):ds=[2**(_+1)*f[t]+ds[min(2*t%n,(-2*t)%n)] for t in range(h+1)]
 tm=ds.index(min(ds));j=tm
 for _ in range(k):seq.append(f[j]); j=min(2*j%n,(-2*j)%n)
 return ds[tm],tm,seq
def check(n,k,mmax=10000):
 h=n//2;m=1<<(k-1); units=all(n%i for i in range(2,int(n**.5)+1))
 if m>h:return
 c=combinations(range(1,h+1),m) if h<=m+4 and m<=16 else (sample(range(1,h+1),m) for _ in range(mmax))
 top=0;worst=None
 for p in c:
  cost,t,terms=dyn(n,p,k)
  if cost>top:top=cost;worst=p,t,terms
  if cost>=n:break
 print(n,k,'prime' if units else 'comp',top,('fail' if top>=n else 'ok'),str(worst)[:200],flush=True)
if __name__=='__main__':
 for k in range(3,7):
  for n in range(2**k+1,2**(k+1)+6,2):
   check(n,k,80)
