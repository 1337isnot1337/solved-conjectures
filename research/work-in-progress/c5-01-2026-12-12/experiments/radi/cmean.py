import numpy as np
from scipy.optimize import differential_evolution
theta=np.cos(np.arange(.5,1200.,1.)*np.pi/1200)
def f(x,k=2):
 a,h=x
 t=a*a+h*h-1+2*a*h*theta
 d=t-np.log1p(t)
 return -np.exp(-k*d/h**2).mean()
for k in [2,3,4,5,6]:
 w=differential_evolution(lambda x:f(x,k),bounds=[(1,5),(.0001,np.sqrt(2*k))],seed=432)
 print(k,w.fun,w.x)
for h in [.01,.1,.25,.5,.75,1.,1.4,1.8,2.]:
 r=np.arange(1,4,.001)
 y=[-f((a,h)) for a in r]
 print(h,max(y),r[np.argmax(y)])
