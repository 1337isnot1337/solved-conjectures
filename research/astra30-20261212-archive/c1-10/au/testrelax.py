import numpy as np
for s in (1.00001,1.1,1.25,1.5,1.8,1.95,2.0,2.2,3,4,6):
 g=np.random.default_rng(79621)
 n=185000
 a=s-1
 r=np.exp(-g.exponential(1.1,n))
 N=r**s;b=N**.5
 U=r**(a/2);T=r*U
 t=U*r**g.random(n)
 z=g.exponential(2,n);z=(1+z)/t
 v=z**.5
 m1=(1+N*z)/(1+z)
 m2=(z+N)/(1+z)
 l=r*(1-U*t)/(1-T*t)*(t*z+U)/(t*z+T)
 theta=g.random(n)*np.pi;c=np.cos(theta);w=np.sin(theta)
 x=(c-w*b*v)**2/(1+N*z);y=(c*v+w*b)**2/(z+N)
 lhs=m1*x*(1-x**a)+m2*y*(1-(y+l*(1-y))**a)
 rhs=c*c+N*w*w-(c*c+r*w*w)**s
 ratio=lhs/np.maximum(1e-12,rhs)
 u=t*v;sign=(c-u*np.sqrt(r)*w)*(u*c+np.sqrt(r)*w);ratio=np.where((sign>=0)&((c-w*b*v)*(c-u*np.sqrt(r)*w)>0),ratio,np.inf);rhs=np.where((sign>=0)&((c-w*b*v)*(c-u*np.sqrt(r)*w)>0),rhs,0);i=np.argmin(ratio);print(f'{s:7g} {ratio[i]:7.5f} neg {(lhs+1e-11<rhs).sum():5} ',*[round(u[i],4) for u in (r,t,z,l,theta,x,y)])
