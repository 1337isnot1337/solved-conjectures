from fractions import Fraction as F
from math import comb,prod
def C(x,p):return prod((x-j)/(p-j) for j in range(p))
c=F(2317,1000);s=F(21,25);r=F(7,6);R=F(7,4)
def H(x,d,k):return x**(d-k)*(c/(1+x))**d
def T(x,d,k):return C(d-k+1+k*x,d-k)/comb(d,k)
def length():
 # check exact radical via rational isolations
 D=lambda t:5*t**2-14*t+4
 for l,u in [(F(32296,100000),F(32297,100000)),(F(247703,100000),F(247704,100000))]:
  assert D(l)*D(u)<0
  v=(4+l)**7/(u*max(abs(1-u),abs(1-l)))
  print('C',float(v**(1/14)),float(c))
  assert v>c**14
def rest():
 assert F(7,4)*(1/s-1)==F(1,3)
 assert H(s,13,2)>T(s,13,2)
 assert c*s/(1+s)>1+(2*s-1)/14
 print('s',float(H(s,13,2)),float(T(s,13,2)),float(c*s/(1+s)))
 assert (c/(1+r))**13>F(3,2)
 for k,p in [(3,5),(2,11)]:
  z=T(r,k+p,k)/r**p
  print('r',k,p,z,float(z));assert z<F(3,2)
 for k in (2,3,4):
  for q in [r,R]:print(k,q,float(T(q,13,k)),float(H(q,13,k)))
length()
rest()
