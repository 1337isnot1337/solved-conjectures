import math
import numpy as np
def C(s,r,t=None,z=None):
 a=s-1; N=r**s; b=np.sqrt(N);U=r**(a/2);T=r*U
 if t is None:t=T
 if z is None:z=1/t
 l=r*(1-U*t)/(1-T*t)*(t*z+U)/(t*z+T)
 mu=r*(U-t)/(t-T+1e-30)*(1+z*U*t)/(1+z*T*t)
 A=np.minimum(1,a+s*mu)
 # d1=a+s*mu near 1 and 1 near 0. d1 >= 1+x if mu>=1
 B=np.minimum(1.,np.maximum(a,s*(1+mu)-1))
 g1=1+np.minimum(1.,np.maximum(0.,mu-1.))
 g2=A
 g3=a*(1-l)
 g4=g3*(1+.5*(1-a)*(1-l))
 # formula weight indexing
 # m1=(1+Nz)/(1+z), m2=(z+N)/(1+z)
 # ai wrt f=(e1,f1,e2,f2) times (1-N)
 # from Ma
 d1=(1-N)**2/(s*(1-r)-1+N)
 d2=(1-N)**2/(1-N-s*(1-r)*r**a)
 # contribution /g1: [1, bv], /g2: [bv,-1], /g3: [v,-b], /g4:[b,v]
 v=np.sqrt(z)
 i=d1-(1/g1+N*z/g2+z/g3+N/g4)/(1+z)
 j=d2-(N*z/g1+1/g2+N/g3+z/g4)/(1+z)
 k=b*v*(1/g1-1/g2-1/g3+1/g4)/(1+z)
 return (i+j-np.sqrt((i-j)**2+4*k*k))*a/2
if __name__=='__main__':
 for s in (1.01,1.1,1.2,1.5,1.7,1.9,1.99):
  print(s,' '.join('%+.6f'%C(s,r) for r in (.01,.1,.2,.4,.55,.7,.8,.9,.97,.995)))
