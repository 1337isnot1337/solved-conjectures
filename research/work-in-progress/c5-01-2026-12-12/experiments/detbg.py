import numpy as np
from scipy.special import gammaln,digamma,logsumexp
from scipy.optimize import minimize_scalar
from math import log,e
def L(p):
 return 1+np.log(p)+p*gammaln(1+1/p)
def Ld(p):
 return (1-digamma(1+1/p))/p+gammaln(1+1/p)
def phis(l,t,w):
 p=t*l/(1-l+t*l)
 s=p@w
 return -(np.log(1-l+t*l)@w)+s*log(t)+L(s),s
def best(l,w=None):
 if w is None:w=np.repeat(1/len(l),len(l))
 r=minimize_scalar(lambda x:phis(l,np.exp(x),w)[0],bounds=(-20.,0.),method='bounded')
 t=np.exp(r.x)
 return (r.fun,phis(l,t,w)[1],t)
if __name__=='__main__':
 N=5000;x=np.cos(np.pi*(np.arange(N)+.5)/N)
 for d in [2,3,4,5,6,7,8,10,16,25,50,100,1000]:
  l=x**2*4*(d-1)/d**2
  w=(1-x**2)/(1-l);w/=w.sum()
  q,p,t=best(l,w)
  r=2*(1+(d-1)*np.log1p(-1/d))
  print('tree',d,*(round(v,8) for v in [r,q,p,t,(q-r)*d*d]))
 print('cycle')
 for gamma in [.5,.51,.55,.625,.7,.75,.8,.9,.95,.999]:
  l=1-2*gamma*(1-gamma)*(1-x)
  q,p,t=best(l)
  print(gamma, *(round(v,7) for v in [2*(1+log(gamma)),q,p,t]))
 print('complete - diagonal')
 for d in [2,3,4,5,6,7,8,10,16,25,50,100,1000]:
  l=np.full(d+1,1./d**2);l[0]=1
  q,p,t=best(l)
  r=2*(1+(gammaln(d+2)+log(np.polynomial.polynomial.polyval(-1,np.exp(-gammaln(np.arange(min(21,d+2))+1)))))/(d+1)-log(d))-L(1/(d+1))
  print('der',d,*(round(v,9) for v in [r,q,p,t,(q-r)*d*d]))
