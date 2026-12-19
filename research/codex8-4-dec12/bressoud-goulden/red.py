from itertools import combinations,product
from collections import Counter,defaultdict
import numpy as np,random
def red(n,t,k):
 A=[(i,j) if t>>r&1==0 else (j,i) for r,(i,j) in enumerate(combinations(range(n),2))]
 bias=tuple(sum(j==v for i,j in A)for v in range(n))
 ys=defaultdict(Counter)
 for ed in combinations(A,k):
  x=[0]*n;y=list(bias)
  for i,j in ed:x[i]+=1;y[j]-=1
  ys[tuple(x)][tuple(y)]+=1
 X=np.array(list(ys));M=np.zeros((len(X),len(X)),dtype=float)
 for j,yy in enumerate(ys.values()):
  Y=np.array(list(yy))
  r=X[:,None,:]+Y[None,:,:]
  P=np.full(r.shape[:2],(-1)**(k+t.bit_count()))
  for a,b in combinations(range(n),2):P*=np.sign(r[:,:,b]-r[:,:,a])
  M[:,j]=P@np.array(list(yy.values()))
 return M
if __name__=='__main__':
 random.seed(5)
 for n in range(5,8):
  for t in random.sample(range(1<<(n*(n-1)//2)),12):
   k=n*(n-1)//4
   if n==7:k=5
   M=red(n,t,k)
   e=np.linalg.eigvals(M);e=e[abs(e)>.01]
   maxt=max(abs(np.angle(e)),default=0)
   print(n,t,len(M),np.trace(M),len(e),round(maxt,3),e[np.argmin(e.real)]if len(e)else'',flush=True)
