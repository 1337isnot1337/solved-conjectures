from fractions import Fraction as F
from math import comb
def balanced(n,d):
 return sum(k*F(sum(comb(k-1,t)*comb(n-k,d-t)for t in range(d//2+1,d+1)),comb(n-1,d))for k in [(n+j)//3 for j in range(3)]if k)/n
for gap in range(1,9):
 t=[]
 for n in range(1,56+gap):
  r=max(0,(n-gap+1)//2)
  if r>=28:continue
  p=[balanced(n,d)for d in range(n)]
  z=0
  for k in range(r,n):
   z+=(min(2*k+1,n)-min(2*k-1,n)if k>r else min(2*r+1,n))*max(p[k:])
  t.append((z,n))
 z,n=max(t)
 print(gap,n,z,float(z),[n for z,n in t if z>=1][:10],flush=True)
