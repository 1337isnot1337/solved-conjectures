from math import gcd
import numpy as np
from itertools import product
from functools import lru_cache
@lru_cache(None)
def divs(m):return [i for i in range(1,m+1) if m%i==0]
@lru_cache(None)
def mu(n):return 1 if n==1 else -sum(mu(i) for i in divs(n) if i!=n)
@lru_cache(None)
def phi(n):return sum(i*mu(n//i) for i in divs(n))
def trace(j,d):
 return sum(i*mu(d//i) for i in divs(gcd(j,d)))
def test(C,verbose=False):
 m=len(C)-1
 M=m//(m&-m)
 d=divs(M)
 RR=np.array([[trace(2*j+1,q) for j in range(m)] for q in d],dtype=np.int64)
 T=np.asarray([np.convolve(C,r)[:m] for r in RR])
 active = np.nonzero(RR@C[:-1]==-C[-1]*RR[:,0])[0]
 # use product periodic zero, condition above too weak
 active=[i for i in range(len(d)) if not any(np.fft.fft(C[:-1]+[0] if False else np.r_[C[0]+C[-1],C[1:-1]])[j*m//d[i]].__abs__()>1.e-5 for j in range(d[i]) if gcd(j,d[i])==1)]
 d=[d[i] for i in active]
 T=T[active]
 K=T@T.T-m*np.diag([phi(i) for i in d])
 g=gcd(*np.flatnonzero(C)[1:])
 if verbose:print('m',m,'g',g,'d',d,'K/m',np.round(K/m,2),flush=True)
 return d,K
def gen(ms,ss):
 a=np.array([1])
 for m,s in zip(ms,ss):
  a=np.kron(s**np.arange(m),a)
 return np.diff(np.r_[0,a,0])
if __name__=="__main__":
 for ms,ss in [([3,5],[-1,1]),([3,2,5],[1,-1,1]),([3,5,7],[1,-1,1]),([3,5,7,11],[1,-1,1,-1])]:
  test(gen(ms,ss),True)
