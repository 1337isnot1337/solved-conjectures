import numpy as np
g=np.random.default_rng(1)
def d(Z):
 a,b=Z
 A=(a*a).sum(-1);B=(b*b).sum(-1);D=(a*b).sum(-1)
 V=np.sqrt(np.maximum(0.,A*B-D*D)); L=np.sqrt(A+B+2*V)
 x=(A+V)/L;y=(B+V)/L;z=D/L
 return np.array([(1+y[:,None])*a-z[:,None]*b,(1+x[:,None])*b-z[:,None]*a])/(1+L+V)[None,:,None]
for n in (2,3,5):
 k=12000;C=np.exp(g.normal(size=(2,k,n))*1.2+g.uniform(-4,5,size=(1,k,1)))
 for mode in (0,1,2):
  S=(g.random(size=C.shape)>.45)
  T=np.where(S,C,C*g.random(size=C.shape))
  if mode==1:T[0]*=np.sign(g.random(size=T[0].shape)-.2)
  if mode==2:T=np.where(S,C,C*.999)
  gap=(S*(T*d(T)-C*d(C))).sum((0,2))
  i=gap.argmin()
  print(n,mode,gap[i],(gap<-1e-6).sum(),flush=True)
  if n==2 and gap[i]<-1.e-6:print(T[:,i],C[:,i],flush=True)
