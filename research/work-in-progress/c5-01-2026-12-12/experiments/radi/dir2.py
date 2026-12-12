import numpy as np
from math import pi, sqrt
def B(s,what):
 c=.231
 x=np.minimum(s,6.8)
 g=np.sqrt(1+x)*np.cos(x*c)-.645*(s-x)
 if what==1:return g
 # x<6.8
 return g-np.exp(s/2)*np.maximum(0,s-what[0])/(s+what[1])
t=np.arange(.02,18,.04)
w=np.exp(-t*t/2)*.04*np.sqrt(2/np.pi)
for p in [.76,.77,.78,.79,.80,.81,.82,.83,.84,.85]:
 s=p*t[:,None]**2+(1-p)*t[None,:]**2
 print(p,' '.join([str(round(w@B(s,k)@w,5)) for k in [(6.8,0),(6.8,1),(6.8,2),(6.8,3),(6.65,4),(6.7,5)]]),flush=True)
