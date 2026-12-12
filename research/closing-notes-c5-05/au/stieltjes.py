import numpy as n
def calc(b,s,u):
 g=1-b; j=n.sin(n.pi*b);c=n.cos(n.pi*b)
 Hs=(1+s)/(1+s**g*(c-1j*j))
 H=(u-1)/(u**g-1);p=u**b
 h=p-s**b*(c+1j*j)
 coef=(H-Hs)/h
 K=(H[:,None]-H[None,:]);D=u[:,None]-u[None,:]
 with n.errstate(divide='ignore',invalid='ignore'):
  K=K/D
 n.fill_diagonal(K,(1-H*g*u**(-b))/(u**g-1))
 I=H[:,None]-K*(s+u[:,None])
 A=-(I-Hs)/((c-1j*j)*s**g*n.outer(h,h))
 B=-A.imag-n.outer(coef.imag,coef.imag)/Hs.imag
 return n.linalg.eigvalsh(B),n.diag(B)
if __name__=='__main__':
 for b in [.01,.065,.15,.25,1/3,.42,.499,.6]:
  for s in [.02,1,14]:
   eig,d=calc(b,s,n.exp(n.linspace(-6,6,8)))
   print(b,s,'%.5g %.5g %.5g'%(eig[0],eig[-1],d.min()))
