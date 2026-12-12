from gra4 import *
from scipy.optimize import minimize
S=[3,5,10,12]; T=sorted(set(range(1,16))-set(S))
pairs=list(combinations(S,2))
s0=2-2**.5; t=1/7
def rho(a,b):return .5*(np.sqrt(a)+np.sqrt(b))**2
def findd(p,h,par):
 u,r=par # u=invroot d, r=b/(a+b)
 # require R<= 2t - D via z; per unit d
 s=2*(h+4*t-2*p)
 if s<=0: return [1,1,1,1]
 c=(p-.5*max(2*p-s0,p)-2*t)/s
 c=max(c,0)
 a,b=(1-r)*c,r*c
 D=4*a*(p-t)-2*b*(h+2*t)
 if t<=D or u<.01:return [1,1,1,1]
 out=[]
 # use triangle y=z, y'=z', m=max(z,z') and max obtained z=z'; profiles 2,1,1 etc
 for n in (1,2):
  m=0
  for y in [.5,s0,1.]:
   vv=min(1-p-y,1-2*p+h-2*y,(1-2*p+h-y)/2)
   z=(n*(a*vv+b*y)-2*a*p+b*h)
   rhs=rho(t-D,t*u*u)
   m=max(m,((1+u*u)*.5*y+z-rhs)/u/max(y,2*y-s0))
  out.append(m)
 return [*out,D,a]
def solve(p,h,verbose=False):
 def f(x):
  m,n,D,a=findd(p,h,x)
  return max(m,n)
 res=minimize(f,[.8,.12],bounds=[(.15,2),(0,.30)],method='Nelder-Mead')
 m,n,D,a=findd(p,h,res.x)
 # dual nonedges singleton not meeting i: a*y+b*y' <=a+b*(1-p-1)= a-b*p
 u,r=res.x; b=r*a/(1-r)
 viol=a-b*p-2*a*p+b*h
 return round(res.fun,6),np.round(res.x,4),np.round([m,n,D,a,viol],5)
if __name__=='__main__':
 from sttest import ming
 for p in [.527,.54,.57,.58,s0,.6,.62,.65,.68,.70,.73,.75,.8,.85,.9,.95,1.]:
  h=max((k*k*p-1)/(k*(k-1)) for k in [2,3,4,5])
  print(round(p,4),round(h,4),solve(p,h))
