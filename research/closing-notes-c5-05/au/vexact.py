import numpy as n
def ratio(b,t,x,y):
 j=n.sin(n.pi*b);c=n.cos(n.pi*b);g=1-b
 d=(x-y)/2;m=(x+y)/2
 def vals(x):
  D=n.cosh(g*x)+c
  W=n.cosh(b*(x-t/2))*n.cosh(b*t/2)-c
  v=n.cosh(x/2)/D
  f=n.exp((g-b)*x/2)
  return D,W,v/f,v*f
 A,W,d1,f1=vals(x);B,V,d2,f2=vals(y)
 a=n.exp(-b*t/2)-c*n.exp(b*(t/2-m))/n.cosh(b*d)
 h=n.exp(b*t/2)-c*n.exp(b*(m-t/2))/n.cosh(b*d)
 return (a*(d2-d1)+h*(f1-f2))*n.sqrt(A*B/W/V)/(2*n.sinh(d))
if __name__=='__main__':
 from testv import get,env
 for b in [.001,.05,.13,.3,.43]:
  s,M=get(b,1e4,.1,100);y=n.log(s);t=n.log(1e4)
  R=M/env(y,t,b)/.1
  x=y[:,None];i=n.where(x==y,1e-4,0)
  G=ratio(b,t,x+i,y-i)
  print(n.max(n.abs(R-G)),n.max(n.abs(R+G)),R[30,80],G[30,80])
  t,x,y=n.random.default_rng(1).uniform(-120,120,(3,150000))
  R=ratio(b,t,x,y)
  i=n.argmax(n.abs(R))
  print(b,R.min(),R.max(),t[i],x[i],y[i])
