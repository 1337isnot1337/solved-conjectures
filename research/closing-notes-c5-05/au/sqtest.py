import numpy as n
def check(nT,scale=10,indep=True):
 r=n.random.default_rng(2)
 b,v,u,T,z,k=r.random((6,nT))
 c=n.cos(n.pi*b/2);j=n.sin(n.pi*b/2)
 v=v*scale;u=u*scale;T=T*scale
 if indep:
  d=z*scale;h=d+k*scale
 else:
  d=z*scale*b/2; h=z*scale-d
 R=n.cosh(h);S=n.sinh(h);P=n.cosh(d);Q=n.sinh(d)
 H=n.sinh(d+h);E=n.cosh(h-d);F=n.cosh(v)
 D=(P**2-c**2)/P*S/H
 A=E+c*F/P-(P**2-c**2)/P*Q/H
 B=c*E/P+(1-D)*F; w=n.hypot(F+c*R,j*S)
 W=n.hypot(n.cosh(u)-c*P,j*Q)
 f=(A-B*n.cosh(u)+D*n.sinh(v)*n.sinh(u))/w/W
 f2=(B+D*n.sinh(v)-A)/(P-c)/w
 f3=A/(w*P)
 for i in [f,-f,f2,f3]:
  l=i.argmax()
  print('%.8f '%i[l],' '.join('%.4g'%k[l] for k in [c,v,u,d,h]))
for s in [1,7,20]:
 check(160000,s)
