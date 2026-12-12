import cs
import numpy as np
from math import pi,cos
from scipy.optimize import minimize
def tester(l,r,curved=True):
 cs.l=l;cs.m=l+1
 m=l+1
 S=np.sin(np.linspace(0,np.pi/2,151))**2
 t=np.arcsin(np.sqrt(S))/np.pi
 past=np.sin(np.pi*np.arange(l)/l)**2
 alt=np.sin(np.pi*(t[None,:]+np.arange(l)[:,None])/l)**2
 def scalar(x):
  a,b,g,c,d,k=x
  h=c+d*S/(1+k*S)
  out=[]
  for w in [past[:,None],alt]:
   e=(a-b*w-g*w*w)*S+2*w/r
   rate=(S[None,1:]/e[:,1:]).sum(axis=0)
   out.append(np.r_[1/(a+(0 if w.shape[1]==1 else 2/(r*l*l))),rate])
  cost=4/(r*r*l)*(out[0]+out[1])
  v=a-b*S-g*S*S
  return np.array([max(cost/h)-1,max(h/cs.cap(l,v))-1,max(h/cs.cap(m,v))-1])
 def obj(x,info=False):
  if len(x)==5:x=list(x[:2])+[0]+list(x[2:])
  a,b,g,c,d,k=x
  if min(x)<0 or b+g>=2/m or b+g-a>=1/m or a>=2-2*cos(pi/(m+1)) or (2/r-b<1.25*g):return 10+sum(x)
  e=scalar(x)
  if max(e[1:])>=0 and not info:return max(e[1:])+.008
  seam=cs.seam(x)
  if info:return e,seam
  return max(max(e),max(-6*seam))
 def fit(x,steps=2):
  if not curved:x=x[:2]+x[3:]
  print(l,r,'ini',obj(x,True),flush=True)
  for j in range(steps):
   options={'maxiter':120,'xatol':2e-5}
   if j: options['initial_simplex']=np.vstack([x,x*(np.ones((len(x),len(x)))+np.eye(len(x))*.015)])
   z=minimize(obj,x,method='Nelder-Mead',options=options)
   x=z.x
   print(l,r,round(z.fun,6),np.round(x,7),obj(x,True),flush=True)
  return x
 return fit
if __name__=='__main__':
 tester(6,6)([.124403,.166316,.076446,.29,1.2777,.281436])
 tester(5,5.6)([.156,.196,.108,.32,1.16,.336])
 tester(6,6,False)([.127,.21,0,.275,1.28,.433])
