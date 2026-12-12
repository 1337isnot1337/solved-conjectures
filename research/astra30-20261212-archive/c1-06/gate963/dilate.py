import numpy as np,itertools as it
def getd(A,den=6529,trace=False):
  a=np.array(A); idx=np.arange(1,den//2+1); r=(idx[:,None]*a)%den; w=np.minimum(r,den-r)
  n=len(A); need=n.bit_length(); order=np.argsort(w,axis=1); w=np.take_along_axis(w,order,axis=1)
  s=np.zeros(len(w),int); count=s.copy()
  for t in w.T:
    pick=t>s
    count+=pick;s+=pick*t
  h=count.max()
  if trace:print(A,h,(count>=need).sum(),idx[count==h][0],w[count==h][0])
  return (count>=need).sum()
if __name__=='__main__':
 for j in range(1,10):
  n=2**j
  for a in (range(1,n+1), range(1,2*n,2),range(n,2*n),range(2*n,4*n,2),range(n+1,3*n,2),list(range(1,2*n,2))[:n//2]+list(range(2,2*n,2))[:n//2]):
    getd(a,6529,True)
