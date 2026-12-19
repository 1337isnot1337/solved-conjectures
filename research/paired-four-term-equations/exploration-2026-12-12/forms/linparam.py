import numpy as np
from pweight import params
from scipy.optimize import minimize
from math import ceil
def best(a,b):
 r=b/a
 fn,L=params(a,b,256)
 def obj(z):
  a0,a1,a2=z
  t=np.linspace(0,1,1000)
  q=a0+a1*t+a2*t*t
  if min(q+2*t/r)<.0000001 or max(q)>L:return 3
  def f(x,A,B,J):
   v=np.sin(a*np.pi*x)**2
   return a0+a1*v+a2*v*v
  return fn(f)[1]
 aa=[]
 for z in [[.56*L,-1.66*L,0],[.49*L,-.9*L,-.41*L]]:
  res=minimize(obj,z,method='Nelder-Mead',options={'maxiter':180})
  aa.append((obj(res.x),list(res.x)))
 z=min(aa)
 print(a,b,round(r,3),round(z[0],5),np.round(z[1],5),flush=True)
for a,b in [(1,5),(1,6),(1,7),(1,8),(2,11),(2,13),(3,16),(3,19),(5,27),(5,31),(4,23),(9,50),(9,55),(9,62),(20,119),(20,121),(20,141),(20,161)]:
 best(a,b)
