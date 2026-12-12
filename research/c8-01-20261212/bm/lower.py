import szego as sz
from szego import *
from math import log
from functools import lru_cache
def cmom(m,y):
 q=(1-y)*.5
 a=1-2*q*q
 f=np.zeros(2*m+1,complex);f[0]=1
 t0,t1=1,a
 p0,p1=0,1
 z=0
 coeff=np.zeros(2*m,complex)
 for i in range(2*m):
  z+=p1
  coeff[i]=t1+q*z-(i%2)
  t0,t1=t1,2*a*t1-t0
  p0,p1=p1,((2*i+1)*a*p1-i*p0)/(i+1)
 for i in range(2*m):f[i+1]=coeff[:i+1]@f[i::-1]/(i+1)
 f[1:]*=.5
 return f
sz.moments=cmom
def hist(m,r,cut=12,dt=.25):
 t=np.arange(0,cut+dt/2,dt)
 init=norms(m,r)[-1]
 f=np.zeros(len(t),complex)
 N=m*(m-1)
 k0=round(N*r/(3-r))
 def v(tt):
  theta=tt/m;y=r*cm.exp(1j*theta)
  return norms(m,y)[-1]-init+N*cm.log((3-r)/(3-y))-1j*k0*theta
 for i,tt in enumerate(t):f[i]=cm.exp(v(tt))
 s=v(.01)
 mean=s.imag/.01
 sd2=-2*s.real/.0001
 grid=np.arange(-40,41)*.05+mean
 probs=dt/pi*((np.exp(-1j*grid[:,None]*t[None,:])@f).real-.5)
 return np.array([m,r,round(m*log(r),5),round(mean,4),round(sd2,6),round(probs[40],6),round(min(probs[10:71]),6),round(max(abs(f)),6),abs(f[-1])])
if __name__=="__main__":
 for m in [4,8,15]:
  for y in [.2,.63,1,1-.1j]:
   e=D(m)(1+x)
   lhs=sum((int(b)/int(e(1)))*y**i for i,b in enumerate(e))
   rhs=cm.exp(norms(m,y)[-1]-norms(m,1)[-1])*(2/(3-y))**(m*(m-1))
   print(m,y,abs(lhs/rhs-1),flush=True)
 import sys
 m=int(sys.argv[1])
 for j in [0,1,2,3,4,5,6,7,8,9,10,14,16,18,20,25,30,40,60,80,100]:
  print(hist(m,np.exp(-j/m)),flush=True)
