from fractions import Fraction as F
def psi(t):
 s=1
 while t>=2**(s+1):s+=1
 return s-1+t/2**s
def piece(n,q=1,h=4):
 z=F(2*n-2) if n<=h else sum(F(2,2**(j*q*h//n)) for j in range(n))-F(2,2**(q*h))
 return psi(z)/(n*(n-1))
def upper(q,h,k):
 m=2**k
 # n>m use psi(2n) <= k+2+j for 2^j*m<n<=2^(j+1)m; integrated sum = (k+3)/m
 return sum(piece(n,q,h) for n in range(2,m+1))+F(k+3,m)
for q in [1,2,3]:
 for h in [3,4,5,6]:
  print(q,h,[round(float(upper(q,h,k)),6) for k in (4,5,6,7,8)])
