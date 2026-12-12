import numpy as np
for s in (1.00001,1.03,1.1,1.25,1.5,1.75,1.9,1.95,1.99,2.0,2.01,2.2,2.5,3,3.5,5,10,50):
 g=np.random.default_rng(79621)
 n=80000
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
 i=np.argmin(ratio);print(f'{s:7g} {ratio[i]:7.5f} neg {(lhs+1e-11<rhs).sum():5} ',*[round(u[i],4) for u in (r,t,z,l,theta,x,y)])
