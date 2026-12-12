from math import comb
from functools import cache
@cache
def bad(d):return sum(comb(d,i)*2**(d-i) for i in range(d//2+1,d+1))/3**d
@cache
def p(n,d):
 b=0
 for j in (0,1,2):
  k=(n+j)//3
  if not k:continue
  b+=k*sum(comb(k-1,i)*comb(n-k,d-i) for i in range(d//2+1,min(d+1,k)))/comb(n-1,d)
 return b/n
if __name__=='__main__':
 for n in range(2,93):
  d=(n-1)//2
  if n<28 or n%4==3:
   i,j=max((q for q in ((p(n,q),q) for q in range(n) if q>= d)),default=(0,0))
   print(n,j,round(n*i,4),[(q,round(n*p(n,q),3))for q in range(n)if p(n,q)*n>=1][-1:])
