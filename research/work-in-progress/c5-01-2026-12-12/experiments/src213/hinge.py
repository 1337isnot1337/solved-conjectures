def basis(x):return -np.maximum(0.,1.-1./np.sqrt(np.maximum(x,1e-40)))**2
import numpy as np
g=np.random.default_rng(314)
def pair(a,b,c):
 s=a+c; d=np.hypot(a-c,2*b);p=(s+d)/2;q=np.maximum((a*c-b*b)/p,0)
 return p,q
def h(x):return x*basis(x)
def eval(X,C):
 a,b=C
 A=(a*a).sum(-1);B=(b*b).sum(-1);D=(a*b).sum(-1)
 p,q=pair(A,D,B)
 M=np.array([A[:,None]*a+D[:,None]*b,B[:,None]*b+D[:,None]*a])
 # lambda high*(p)=block*P1C ; lambda low*q=block*P2C
 H=(M/C-q[:,None])/(p-q)[:,None]
 x=(X/C)**2
 Y=X*X*(H*basis(p[:,None]*x)+(1-H)*basis(q[:,None]*x))
 f,l=pair((X[0]**2).sum(-1),(X[0]*X[1]).sum(-1),(X[1]**2).sum(-1))
 return h(f)+h(l)-Y.sum((0,2))
for n in [2,3,4,8]:
 k=18000;C=np.exp(g.normal(size=(2,k,n))*1.3)
 for mode in [0,1,2]:
  x=np.exp(g.uniform(-4,4,size=(1,k,1)))*C
  if mode==0:x*=np.exp(g.normal(size=x.shape))
  if mode==1:x*=np.exp(g.normal(size=x.shape)*.02)
  if mode==2:x[1]=x[0]*np.exp(g.normal(size=(k,1)))
  gap=eval(x,C);i=gap.argmin()
  print(n,mode,(gap<-1e-6).sum(),gap[i],flush=True)
  if n==2 and gap[i]<-1e-6:print(x[:,i],C[:,i])
