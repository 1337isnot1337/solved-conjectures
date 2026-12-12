import numpy as np
from scipy.linalg import eigh
def get(a,b,n,E=True):
 x=np.arange(n); h=abs(x[:,None]-x[None,:]); V=((h%b)==0)*(n-a*(h//b))+((h%a)==0)*np.maximum(0,(n-b*(h//a)))
 if E:
  d=np.arange((n-1)//b+1)
  def P(c):return (x[:,None]<n-c*d).astype(float)
  A=P(a);B=P(b)
  V=V+4*(A@B.T+B@A.T)-4
  V=(V+V[::-1,::-1])/2
  size=(n+1)//2
  V=V[:size,:size]+V[:size,::-1][:,:size]
  if n%2: V[-1]*=.5
 return V
def low(a,b,n):
 w=eigh(get(a,b,n),lower=True,eigvals_only=True,subset_by_index=[0,0])[0]
 return round(w,7)
if __name__=='__main__':
 for a,b in [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,7),(3,11),(4,15),(5,19),(2,9),(3,13),(2,11),(2,13),(3,25)]:
  print((a,b),[low(a,b, 14*a*b+t) for t in range(min(b,7))],flush=True)
