from fractions import Fraction as F
from cmath import exp,log,sqrt
from math import pi
def g(p,a):return 1/((p-a)*(1-p))
low=g(F(1,9),F(1,64));high=g(F(4,9),F(1,5))
print(low,high,(5*low+4*high)/1296, float((5*low+4*high)/1296), (5*low+4*high)/1296*F(21,20)**2)
def psi(z,a):
 w=(2*z-1-a)/(1-a)
 u=w+sqrt(w*w-1)
 return u if abs(u)>=1 else 1/u
for p,a in [(1/9,1/64),(4/9,1/5)]:
 R=psi(0,a)
 for h in [1e-2,1e-5,1e-8]:
  v=psi(p+1j*h,a)
  G=log((v*R-1)/(R-v)).real
  print(h,log(v).real/h,G/log(v).real, a**0.5/p)
