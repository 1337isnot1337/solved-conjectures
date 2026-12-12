import numpy as np
from scipy.optimize import root
def cavities(w,x):
 u=x[:3];v=x[3:]
 nxt=[1,2,0];prv=[2,0,1]
 U,W=u[nxt],u[prv];V,Z=v[nxt],v[prv]
 c=1+V+Z+2*V*Z+2*U*W
 a=(U*(1+2*Z)+W*(1+2*V))/c
 b=(1+2*(V+Z)+6*V*Z+4*U*W)/c
 p=w*a;r=w*w*b
 den=r[nxt]+r[prv]+2*p[nxt]*p[prv]
 return np.r_[w*(p[nxt]+p[prv]),w*w]/np.tile(den,2)
def measure(w):
 x=np.r_[w,w] # start
 for _ in range(35):
   x=.25*x+.75*cavities(w,x)
 z=root(lambda y:y-cavities(w,y),x)
 if not z.success and max(abs(z.fun))>1e-8:print('bad')
 u=z.x[:3];v=z.x[3:]
 p1=np.sum(v)+2*(u[1]*u[0]+u[1]*u[2]+u[2]*u[0])
 p2=2*(v[1]*v[0]+v[1]*v[2]+v[2]*v[0])+4*(v[0]*u[1]*u[2]+v[1]*u[0]*u[2]+v[2]*u[0]*u[1])
 p3=6*np.prod(v)
 assert abs(p2+2*p3-1)<1e-5
 return p1/(1+p1+p2+p3),u,v,p3
if __name__=='__main__':
 for i in range(1,41):
  w=np.array([(1-i/100)/2]*2+[i/100])
  p,u,v,p3=measure(w)
  print(i,round(p,6),round(max(abs(u)),5),round(p3,6))
