from dualz import *
from scipy.optimize import differential_evolution
def get(a,S):
 z,t,l=a
 D=.5+t+z;p=.5-t
 u,g,z,v,T,y,la=pr(D,p,.07)
 if z<=1.e-7 or g<=0 or 2*u*z>T or (D<p and not S):return None
 x=z+(T/(2*u)-z)*l
 y=(T-2*u*x)/(2*g)
 if y>1-p or x>p:return None
 return z,t,p,u,g,v,T,x,y,x-z,D
def val(a,mode,S):
 q=get(a,S)
 if q is None:return 1
 z,t,p,u,g,v,T,x,y,s,D=q
 if mode==0:return -(x*(y-v)-p*z/2)/z
 if mode==1:return -(x*(y-v)-p*z/2+u*s-g*y)/z
 if mode==2:return (x*v+z*u+t*t)/z
 if mode==3:return (z*v+z*u+t*t)/z
 if mode==4:return (x*v+z*u+t*t-(x-g)*y)/z
if __name__=='__main__':
 for S in False,True:
  for mode in range(5):
   op=differential_evolution(val,[(0,.39),(-.18,.29),(0,1)],args=(mode,S),tol=1e-6,atol=1.e-11,seed=371,popsize=10,maxiter=141)
   print(mode,S,op.fun,np.round(get(op.x,S),5),flush=True)
