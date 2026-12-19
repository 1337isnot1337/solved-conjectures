from itertools import combinations, product
from collections import Counter
import numpy as np
def matrix(n,t,k):
 A=np.array([(i,j) if t>>r&1==0 else (j,i) for r,(i,j) in enumerate(combinations(range(n),2))])
 bias=np.bincount(A[:,1],minlength=n)
 X=np.array([np.bincount(A[list(c),0],minlength=n) for c in combinations(range(len(A)),k)])
 Y=np.array([np.bincount(A[list(c),1],minlength=n) for c in combinations(range(len(A)),k)])
 R=X[:,None,:]-Y[None,:,:]+bias
 M=np.full(R.shape[:2],(-1)**k)
 for i,j in combinations(range(n),2):M*=np.sign(R[:,:,j]-R[:,:,i])
 return M
for n,t in [(3,0),(3,2),(4,0),(4,2),(4,5),(4,9),(5,0),(5,2),(5,38),(5,176),(5,99)]:
 for k in range(1,n*(n-1)//4+1):
  M=matrix(n,t,k)
  e=np.linalg.eigvals(M)
  print(n,t,k,np.trace(M),np.linalg.norm(M-M.T).round(1),Counter([complex(round(s.real,3),round(s.imag,3)) for s in e if abs(s)>1e-4]).most_common(6))
  if n==3:print(M)
