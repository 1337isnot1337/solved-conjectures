from math import comb,prod
from functools import cache
def dbl(n):
 return prod(range(1,n,2))
def raw(j):return dbl(3*j+(j%2))
@cache
def conn(j):
 return raw(j)-sum(comb(j-1,k-1)*conn(k)*raw(j-k)for k in range(1,j)if k%2==0 or j%2)
for t in ((17,15,13,11,9,7,5) if __name__=="__main__" else ()):
 n=t*3
 print(n,'mean',round(n*(1-conn(t)/raw(t)),5),'p0',round((conn(t)/raw(t))**n,5))
 for s in (1,2):
  def ok(j):return int(j==0)if j<=s else sum(comb(j-1,k-1)*conn(k)*ok(j-k)for k in range(s+1,j+1)if k%2==0 or j%2)
  ok=cache(ok)
  print(s,round((ok(t)/raw(t))**n,5),'given',round(n*(1-conn(t)/ok(t)),5))
 if t==15:
  for j in range(1,8):
   print('size',j, 'raw',round(n*comb(t,j)*raw(j)*raw(t-j)/raw(t),5),'conn',round(n*comb(t,j)*conn(j)*ok(t-j)/ok(t),5))
