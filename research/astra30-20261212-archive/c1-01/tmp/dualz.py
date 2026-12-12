import math, numpy as np
from scipy.optimize import minimize
Y=1.4638772269613257
def pr(D,p,x):
 z=D+p-1;u=(2*D+p-Y)/2;g=(2*p+D-Y)/2;v=u-z;T=p*(1+D-p)-.5
 y=(T-2*u*x)/(2*g);la=g/x
 return u,g,z,v,T,y,la
def calc(D,p,x,a,b,d,e):
 u,g,z,v,T,y,la=pr(D,p,x)
 q=1-(1-z/x)*a**2
 return ((q-la)*(1-d**2)*y-la*e**2*y-(1-z/x)*y*(1-a)*(1-b)*(1-d)*(1-e)-q*v-(1-z/x)*u*b**2)-(z*u+(p-.5)**2)/x
def solve(D,p,verbose=False):
 u,g,z,v,T,y,la=pr(D,p,.07)
 if not(g>0 and u>0 and T>2*u*z and z>0):return None
 lo=max(z,(T-2*g*(1-p))/(2*u));hi=min(p,T/(2*u))
 bounds=[(lo,hi)]+[(0,1)]*4
 pts=[]
 for x in [(lo+hi)/2]:
  for a,b,d,e in [(0,0,0,1),(0,1,0,0),(.5,.5,.5,.5),(.2,.4,.7,.2),(.9,.4,.2,.1)]:
   q=minimize(lambda t: -calc(D,p,*t),[x,a,b,d,e],bounds=bounds,method='L-BFGS-B',tol=1e-12)
   pts.append((-q.fun, q.x))
 val,pt=max(pts,key=lambda x:x[0])
 if verbose: print(round(D,5),round(p,5),round(val,8),pt.round(4),flush=True)
 return val,pt
if __name__=='__main__':
 for D,p in [(.53264706,.49822190),(.54,.49),(.56,.5),(.512,.50),(.54,.53),(.54,.46),(.58,.45),(.54,.54),(.56,.54),(.61,.43),(.51,.496)]:solve(D,p,True)
