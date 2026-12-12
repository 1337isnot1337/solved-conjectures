import numpy as np
import math
s=4
w=np.arange(8192)/8192
theta=w*np.pi
H= (s*np.sin(theta))**2/np.maximum(1e-22,np.sin(s*theta)**2)
H[0]=1
A=2/s*H
def acc(c):return sum(np.interp((w+j)/s,w,1/c,period=1)for j in range(s))
lams=[];deltas=[]
for t in np.arange(.6,1.15,.025):
 x=1/math.sqrt(2*(1+t*t))
 v=np.r_[t*x,x,x,t*x]
 delta=s*s*sum(np.diff(np.r_[0,v,0])**2)
 lam=4*s*(2*x*t)**2
 deltas.append(delta);lams.append(lam)
 c=A+delta
 for k in range(16):
  c=A+delta-lam*acc(c)
  if c.min()<0:break
 print('fixed',round(t,4),k,round(c.min(),3),w[np.argmin(c)],flush=True)
c=A+min(deltas)
for k in range(20):
 d=acc(c)
 trials=np.array([A+v-l*d for v,l in zip(deltas,lams)])
 print('vary',k,np.min(trials),flush=True)
 if np.min(trials)<0:break
 c=np.min(trials,axis=0)
