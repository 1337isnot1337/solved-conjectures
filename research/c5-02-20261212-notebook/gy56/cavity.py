from scipy.optimize import root
from math import comb,factorial
import numpy as np
def coeffs(d,u,v):
 p=np.zeros(d+1)
 a=np.zeros_like(p)
 b=np.zeros_like(p)
 for x in range(d+1):
  for y in range((d-x)//2+1):
   m=factorial(x+y)*comb(d,x)*comb(d-x,2*y)*comb(2*y,y)*v**x*u**(2*y)
   p[x+y]+=m;b[x+y]+=m*(1+x+y)
   if 2*y<d-x:a[x+y]+=m*(1+x+y)*(d-x-2*y)*u/(y+1)
 return p,a,b
def f(d,x):
 u,v=x
 p,a,b=coeffs(d-1,u,v)
 a,b=a.sum()/p.sum(),b.sum()/p.sum()
 z=(d-1)*(b+(d-2)*a*a)
 return [u-(d-1)*a/z,v-1/z]
for d in list(range(2,11))+[20]:
 a=root(lambda x:f(d,x),[1/d,1/(d*(d-1))])
 u,v=a.x
 p=coeffs(d,u,v)[0];p/=p.sum()
 print(d,'%.6g %.6g %.6g %.6g'%(u,v,p[1],p@np.arange(d+1)),a.success)
