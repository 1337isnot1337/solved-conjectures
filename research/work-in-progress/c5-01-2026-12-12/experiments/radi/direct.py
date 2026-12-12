import numpy as np
from math import pi, sqrt
def B(s,what):
 c=.231
 x=np.minimum(s,6.8)
 g=np.sqrt(1+x)*np.cos(x*c)-.645*(s-x)
 if what==1:return g
 # x<6.8
 if what==2:return g-np.exp(np.minimum(600.,s/2))*np.minimum(np.maximum(c*(s-6.8),0.),1.)*np.exp(-5.55/np.maximum(s,.001))
 if what==3:return g-np.exp(np.minimum(600.,s/2))*np.minimum(np.maximum(c*(s-6.8),0.),1.)*.6
 # phase loss without min -> want convex saturating
 if what==4:return g-np.exp(np.minimum(600.,s/2))*np.maximum(c*(s-6.8),0.)*.5
 if what==5:return g-np.exp(np.minimum(600.,s/2))*np.minimum(np.maximum(c*(s-6.8),0.),.6)
 if what==6:return g-np.exp(np.minimum(600.,s/2))*(.125*np.maximum(s-6.8,0)+.025*np.maximum(s-9,0))
 if what==7:return g-np.minimum(1.,np.exp(np.minimum(300.,.18*(s-14))))*np.exp(np.minimum(300.,s/2))*np.maximum(0.,1.-np.exp(-.65*(s-6.8)))
t=np.arange(.02,18,.04)
w=np.exp(-t*t/2)*.04*np.sqrt(2/np.pi)
for p in [.76,.77,.78,.79,.80,.81,.82,.83,.84,.85]:
 s=p*t[:,None]**2+(1-p)*t[None,:]**2
 print(p,' '.join([str(round(w@B(s,k)@w,5)) for k in range(1,8)]),flush=True)
