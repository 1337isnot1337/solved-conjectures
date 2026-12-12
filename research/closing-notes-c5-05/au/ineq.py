import numpy as n
def data(a,b,y):
 j=n.sin(n.pi*a);c=n.cos(n.pi*a);z=y[None,:];y=y[:,None];d=(y-z)/2;e=n.exp(a*(y+z)/2);D=n.sinh(a*d)**2+j*j
 with n.errstate(divide='ignore',invalid='ignore'):
  B=(n.cosh(a*y)+n.cosh(a*z))/2-c*n.cosh(a*b)-D*e*n.where(d==0,1-a,n.sinh((1-a)*d)/n.sinh(d))
  K=j/(2*n.pi)*n.where(d==0,1/a,n.sinh(d)/n.sinh(a*d))/D/n.sqrt((n.cosh(y)+n.cosh(b))*(n.cosh(z)+n.cosh(b)))
 return B,K
def test(a,b=0,step=.1):
 y=n.arange(-300,301)*step
 j=n.sin(n.pi*a);c=n.cos(n.pi*a)
 B,K=data(a,b,y)
 W=n.cosh(a*y)-c+ n.cosh(a*b)-1
 R=B/n.sqrt(n.outer(W,W))
 L=n.cosh((a+.5)*b)/n.cosh(.5*b)
 R2=K.sum(axis=0)*step*W/L
 print('%.3g'%a,' '.join('%.6g'%k for k in[R.min(),R.max(),R2.max(),R2[300], n.max(n.abs(B*K).sum(axis=0)*step/L)]))
if __name__=='__main__':
 for a in [.001,.01,.03,.07,.1,.15,.2,.25,1/3,.4,.45,.49,.5,.6,.7,.8,.9]: test(a)
