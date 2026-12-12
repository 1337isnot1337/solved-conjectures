from core import *
import numpy as np
import cmath as cm
from math import pi
def moments(m,y):
 a=(3-y)/(1+y)
 c=np.zeros(2*m+1,dtype=complex)
 # f=sqrt(1+z)/(1-a z)^.5, [1+(1-a)z-az²] f'= (1+a) f/2
 c[0]=.5
 for j in range(2*m): c[j+1]=((.5*(1+a)+(a-1)*j)*c[j]+a*(j-1)*c[j-1])/(j+1)
 c[0]=1
 return c
def norms(m,y):
 c=moments(m,y)
 norm1=1
 R=np.zeros(m,dtype=complex)
 T=np.zeros(2*m+1,dtype=complex);T[0]=1
 for j in range(1,2*m-1):
  v=T[:j]@c[j:0:-1]/norm1
  if j%2==0:R[j//2]=cm.log((1+v)*norm1)
  norm1*=1-v*v
  T[1:j+1]-=v*T[j-1::-1]
 return np.cumsum(R)
def noise(m,indices,t):
 beta=norms(m,1)[indices-1]
 l=np.zeros((len(indices),len(t)),dtype=complex)
 for j,tt in enumerate(t):
  z=tt/m
  y=cm.exp(1j*z)
  val=norms(m,y)[indices-1]-beta
  l[:,j]=np.exp(val+np.log(np.cos(z/2))*indices*(indices-1))
 return l
if __name__=='__main__':
 for m in [3,6,12]:
  d=D(m)
  for v in (.15,1.,5.,9.):
   w=cm.exp(1j*v/m)
   a=sum(int(t)*((1+w)/2)**i*2**i for i,t in enumerate(d))/int(d(2))*cm.exp(-.5j*(m-1)*v)
   print(m,v,a,noise(m,np.array([m]),[v])[0,0])
