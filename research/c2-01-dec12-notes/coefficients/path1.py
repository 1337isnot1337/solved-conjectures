from sim import kstep
import numpy as np
def W(s,N):
 w=np.zeros((len(s),N+1));w[:,1]=s
 for j in range(2,N+1):
  w[:,j]=2*(1-s)*w[:,j-1]-w[:,j-2]+s*np.sum(w[:,1:j-1]*w[:,j-2:0:-1],axis=1)
 return w
def recip1(s,N):
 m=np.arange(N+1);x=np.sign(1)
 p=np.ones((len(s),N+1))
 p[:,1]=1-2*s
 for i in range(2,N+1):
  p[:,i]=((2*i-1)*(1-2*s)*p[:,i-1]-(i-1)*p[:,i-2])/i
 p[:,1:]-=p[:,:-1]
 return .5*(p+(m==0))
def mul(a,b):
 return np.array([np.sum(a[:,:j+1]*b[:,j::-1],axis=1)for j in range(a.shape[1])]).T
def calc(q,x,g,h,N):
 u=kstep(q,1,N)@(x**np.arange(N+1))
 f=np.convolve(u,u)[:N+1]
 s=np.concatenate((q*g,q+(1-q)*g)); weights=np.r_[q*h,(1-q)*h]
 w1=W(np.array([q]),N)
 r=recip1(s,N)
 ref=mul((np.arange(N+1)+1)[None,:],r)
 f2=recip1(g,N)*x**np.arange(N+1)
 a=f2[:,-1:]
 for j in range(N-1,-1,-1):
  a=np.c_[a,np.zeros(len(g))]
  a=mul(w1[:,:a.shape[1]],a)+np.c_[f2[:,j],np.zeros((len(g),a.shape[1]-1))]
 coeff=mul(f[None,:],np.r_[a,r[len(g):]])
 y=weights@(np.abs(coeff)**2/ref)
 return y*2/(2+np.arange(N+1)),(weights@(coeff*np.r_[np.full(len(g),x),np.ones(len(g))][:,None]))
if __name__=='__main__':
 m=22;g,h=np.polynomial.legendre.leggauss(48);g=g/2+.5;h=h/2
 for q in [.01,.1,.3,.5,.9,.98]:
  for th in [0,.1,.5,1.5,3.1415926]:
   r,y=calc(q,np.exp(1j*th),g,h,m)
   print(q,th, round(r[1:].max(),7), 1+np.argmax(r[1:]),r[1:5].round(5),flush=True)
