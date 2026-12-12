import numpy as np
import sys
for s in [1.0001,1.025,1.1,1.25,1.5,1.7,1.95,2,2.5,3,4,6]:
 g=np.random.default_rng(731)
 n=149999
 r=np.exp(-g.exponential(1,n))
 U=r**((s-1)/2);T=r*U;N=r**s
 t=U*r**g.random(n)
 v=np.sqrt((1+g.exponential(1.6,n))/t);u=t*v
 w=1/np.hypot(1,u)/np.hypot(1,v)
 a,b,c,d=w*(1+U*u*v),w*(v-u*U),w*(U*v-u),w*(u*v+U)
 A,B,C,D=w*(1+T*u*v),w*(v-u*T),w*(u-T*v),w*(u*v+T)
 m=a*A-c*C
 alp=b**(s+1)/B**(s-1)
 bet=d**(s+1)/D**(s-1)
 x=g.uniform(size=n);y=1-x;k=np.sqrt(x*y)*g.random(n)**.5
 if 'rank' in sys.argv:k=np.sqrt(x*y)
 if 'base' in sys.argv:
  x=1/(1+u*u)*(1+r*u*u)/(1+r)
  y=1-x;k=u/(1+u*u)*(1-r)/(1+r)
  dx=np.exp(.0002*g.normal(size=n));dy=np.exp(.0002*g.normal(size=n))
  k=k*dx*dy;x=x*dx*dx;y=y*dy*dy
 z=np.hypot(x-y,2*k)
 h=((x+y+z)/2)**s+np.maximum(0,(x+y-z)/2)**s
 hmn=m**(1-s)*(a*a*x-2*a*c*k+c*c*y)**s
 hp=alp*(x+d/b*k)**s+bet*(y+b/d*k)**s
 ratio=(hmn+hp)/h
 i=np.argmax(ratio)
 print(s, round(ratio[i]-1,12),(ratio>1+1.e-12).sum(),*[round(l[i],4) for l in (r,t,u,v,x,y,k,a,b,c,d)],flush=True)
