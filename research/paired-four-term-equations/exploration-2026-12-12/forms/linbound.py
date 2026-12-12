import numpy as np
from scipy.optimize import minimize
from math import pi,sin,cos,ceil
def setup(l,r,edge=True):
 m=l+1
 s=np.linspace(0,1,201)+1e-14
 us=[np.sin(np.arange(k)*np.pi/k)**2 for k in range(2,l+1)]
 def code(q,z):
  a,b=q
  L=2-z
  g=1.
  p=1.
  # chebyshev: K=(U_{k-1}+1)/U_k. inverse rescale
  P=1.;Q=L
  for i in range(2,b+1):P,Q=Q,L*Q-P
  return Q/(P+1.)
 def strip(k,a):
  return np.eye(k)*(2-a)-np.eye(k,k,1)-np.eye(k,k,-1)
 def seam(a,b,c,d):
  T=np.zeros((l+m,l+m))
  T[:l,:l]=strip(l,a)*.5
  T[l:,l:]=strip(m,a)*.5
  for j in [0,l-1,l,l+m-1]:T[j,j]-=.5*c+.25*d
  T[l-1,l+m-1]+=d/4
  T[l+m-1,l-1]+=d/4
  ids=np.arange(l)
  T+=np.eye(l+m)*(b*.25)
  T[ids,ids+m]-=b*.25;T[ids+m,ids]-=b*.25
  return np.linalg.eigvalsh(T)[0]
 def test(p,detail=False):
  a,b,c,g=p
  d=g-c
  if min(a,b,c,g)<0 or b>2/m or a>=2-2*cos(pi/(m+1)):return 1.
  # use short-to-long Poisson convex upper
  t=a-b+2/(r*s)
  y=np.sqrt(a/t)
  W=r*r*a/(8*y)*np.tanh(l*np.arctanh(y))
  cost=1/W
  z0=code((a,m),a)
  z1=code((a,l if b>a else m),a-b)
  errors=[c-z0,g-z1,max(cost-c-d*s)]
  if edge:errors.append(-5*seam(a,b,c,d))
  if detail:return errors
  return max(errors)
 return test
if __name__=='__main__':
 for l,r in [(5,5.9),(6,6),(6,6.5),(7,7),(7,7.5),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15)]:
  test=setup(l,r)
  a=6.5/(l+2)**2
  p=[a,a*1.44,.45,.90]
  res=minimize(test,p,method="Nelder-Mead",options={'maxiter':600})
  print(l,r,round(res.fun,5),np.round(res.x,6),np.round(test(res.x,True),5),flush=True)
