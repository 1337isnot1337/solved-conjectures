from math import comb,factorial as fac
from fractions import Fraction as Q
def a(k,n):return sum(comb(k,j)*comb(n+k-j-1,k-1) for j in range(min(k,n)+1))
def inv(M):
 n=len(M);m=[row+[int(i==j) for j in range(n)] for i,row in enumerate(M)]
 for k in range(n):
  m[k]=[Q(x,m[k][k]) for x in m[k]]
  for i in range(n):
   if i!=k:m[i]=[v-m[i][k]*w for v,w in zip(m[i],m[k])]
 return [r[n:] for r in m]
def c(k,n,p):return Q(2*k*fac(n+p),fac(p-k)*fac(p+k)*fac(n-p-1)*(n*n-k*k))
if __name__=='__main__':
 for p in range(1,10):
  m=inv([[a(2*j+1,n)for j in range(p)]for n in range(1,p+1)])
  for n in (p+1,p+2):
   print(p,n,[abs(sum(a(2*j+1,n)*m[j][k-1] for j in range(p)))/c(k,n,p) for k in range(1,p+1)])
