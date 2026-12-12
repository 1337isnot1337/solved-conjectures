import numpy as n
def ratio2(b,t,x,y,degree=0):
 j=n.sin(n.pi*b);c=n.cos(n.pi*b);g=1-b
 d=(x-y)/2; m=(x+y)/2
 u=b*m;v=g*m;t=b*t/2
 C=n.cosh(u-t);T=n.cosh(t);R=n.cosh(g*d);S=n.sinh(g*d)
 P=n.cosh(b*d);Q=n.sinh(b*d);H=n.sinh(d);E=n.cosh((g-b)*d);F=n.cosh(v)
 D=(P**2-c**2)/P*S/H
 A=E+c*F/P-(P**2-c**2)/P*Q/H
 B=c*E/P+F
 N=A*T-B*C+D*n.cosh(v+u-t)
 K=n.hypot(F+c*R,j*S)*n.sqrt((C*T-c*P)**2+Q*Q*(T*T-c*c))
 if degree==1:return N,K
 return N/K
if __name__=='__main__':
 from vexact import ratio
 for b in [.001,.015,.05,.13,.22,.28,.3,.4,.48]:
  t,x,y=n.random.default_rng(1).uniform(-100,100,(3,300000))
  R=ratio2(b,t*.05,x*.04,y*.04)
  G=ratio(b,t*.05,x*.04,y*.04)
  print(n.max(n.abs(R-G)),R[0],G[0])
  R=ratio2(b,t,x,y)
  i=n.argmax(n.abs(R))
  print(b,R.min(),R.max(),t[i],x[i],y[i])
