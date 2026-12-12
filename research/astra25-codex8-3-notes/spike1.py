from math import comb
from fractions import Fraction as Q
for p in range(1,13):
 t=[]
 for m in range(0,15*p+1):
  a=comb(2*p+m-1,m)
  h=Q(a*(2*p+m),2*(p+m))
  g=sum(((-1)**(k+1)*k*t[m-k] for k in range(1,m+1)),Q(0))
  t.append(h)
  d=sum(comb(2*p+m-k-1,m-k) for k in range(1,m+1,2))
  delta=2*p*d-4*p*g
  if delta>0:
   print(p,m,delta,h,float(delta/h))
   break
