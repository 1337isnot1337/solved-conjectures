from path1 import W,recip1,mul
from sim import *
from scipy.special import binom
def fixed(m,ps=(1,2,3,4,6,8,10,15,20,30),M=48):
 g,h=np.polynomial.legendre.leggauss(M);g=g/2+.5;h=h/2
 rng=np.random.default_rng(865413)
 for q in (.2,.5,.8,.93,.985,.9995):
  s=np.r_[q*g,q+(1-q)*g];weights=np.r_[q*h,(1-q)*h]
  r=recip1(s,m)
  w1=W(np.array([q]),m)
  wM=np.eye(m+1)
  for j in range(1,m+1):wM[:,j]=np.convolve(wM[:,j-1],w1[0])[:m+1]
  for th in [.001,.2,1.5,np.pi]:
   x=np.exp(1j*th)
   f=curve([1,x],[q],m)
   rec=recip1(g,m)*x**np.arange(m+1)
   a=np.r_[rec@wM.T,r[len(g):]]
   worst=(-1,None)
   for p in ps:
    WTS=p*s**(p-1)*weights
    m1=np.arange(m+1)
    k=binom(2*p-1+m1,m1)
    F=power(f,2*p)
    true=mul(F[None,:],a)
    ref=mul(k[None,:],r)
    T=k*(2*p+m1)/(2*(p+m1))
    assert abs(WTS@ref/T-1).max()<1e-8
    U=WTS@abs(true)/T
    V=WTS@(abs(true)**2/ref)/T
    for score in [U,V]:
     if max(score[1:])>worst[0]:worst=(max(score[1:]),(p,1+score[1:].argmax(),'absolute' if score is U else 'square'))
   print(q,th,worst,flush=True)
if __name__=='__main__':fixed(34)
