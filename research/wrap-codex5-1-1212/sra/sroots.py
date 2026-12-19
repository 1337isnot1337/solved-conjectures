import sys
sys.path.insert(0,'.')
import scmod as S
import numpy as np
from math import prod
def coeff(lam,q,t):
 n=len(lam); cs=S.split_coeffs(S.macdonald(lam,q,t),t,n)
 c=np.array([[float(y) for y in x] for x in cs])
 c=(c.T/c.sum(axis=1)).T
 for j in range(n+1):
  c[j]*=t**(j*(j-1)//2)*prod((1-t**(n+1-i))/(1-t**i) for i in range(1,j+1))
 return c
bad=set()
def check(A,x,params):
 dx=A[:,1:]@((np.arange(1,A.shape[1]))*x**np.arange(0,A.shape[1]-1,dtype=float));F=A@(x**np.arange(0,A.shape[1],dtype=float))
 pol=F*(-1)**np.arange(len(F)); dpol=dx*(-1)**np.arange(len(F))
 ys=np.roots(pol)
 def failure(test):
  if test not in bad:
   print(test,params,x,ys,flush=True)
   bad.add(test)
 if np.max(abs(ys.imag))>1e-6:
  failure('complex');return
 ys=sorted(ys.real,reverse=True)
 v=[-np.polyval(dpol,y)/np.polyval(np.polyder(pol),y)/y for y in ys]
 if min(ys)<0:failure('negative')
 if min(-np.diff(v))< -1e-5:
  if 'speed' not in bad:print('speeds',v,flush=True)
  failure('speed')
 if min(-np.diff((dx/F),n=2))< -1e-7: failure('turan')
 if min(ys[i]*params[-1]-ys[i+1] for i in range(len(ys)-1))< -1e-7:failure('spacing')
for n in (3,4,5):
 for q,t in [(.5,.4),(.3,.7),(.05,.85),(.8,.2),(.65,.65)]:
  for d in range(1,10):
   for lam in S.parts(d,n):
    if lam[-1]>0:continue
    A=coeff(lam,q,t)
    for x in (1.,1.1,1.3,1.5,2,3,5,7,13,30):
      check(A,x,(lam,q,t))
  print(n,q,t,bad,flush=True)
