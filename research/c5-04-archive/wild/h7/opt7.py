import dup7 as d
from dup7 import *
from scipy.optimize import minimize
d.cov=cache(d.cov)
def optimize(n,m,s,cc=(0,1)):
 t=(n-7)//3
 def f(y):
  return 100*best(n,y[:-2],m,*y[-2:])
 ans=minimize(f,np.r_[s,cc],method='SLSQP',bounds=[(-3,1)]*(t+1)+[(0,1)]*2,options={'ftol':1e-11,'maxiter':60,'disp':False})
 return ans.x,ans.fun/100
if __name__=='__main__':
 n=37;start=v0(n)
 for m in (666,600,530,450,333):
  x,c=optimize(n,m,start)
  print(m,'optimized',round(c,8),np.round(x,5).tolist(),flush=True)
  if m==666:print(best(n,x[:-2],m,*x[-2:],True),flush=True)

