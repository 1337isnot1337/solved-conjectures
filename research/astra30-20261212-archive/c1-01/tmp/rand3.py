from dualz import *
from scipy.optimize import differential_evolution
def val(a):
 D,p,s,*S=a
 z=D+p-1;u=(2*D+p-Y)/2;g=(2*p+D-Y)/2;v=u-z;T=p*(1+D-p)-.5
 if z<=1.e-5 or g<=0 or 2*u*z>T or D<p:return 1
 x=z+(T/(2*u)-z)*s
 if (T-2*u*x)/(2*g)>1-p:return 1
 return -x*calc(D,p,x,*S)/z
for seed in range(10):
 op=differential_evolution(val,[(.5,.82),(.21,.61)]+[(0,1)]*5,tol=1.e-5,atol=1.e-10,seed=seed,popsize=7,maxiter=160)
 print(op.fun,op.x,flush=True)
