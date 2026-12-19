from spin import matrix,np,combinations
from math import comb
for n,t in [(3,2),(4,0),(4,2),(4,5),(4,9),(5,0),(5,2),(5,38),(5,176),(5,99)]:
 N=n*(n-1)//2
 for k in range(1,N//2+1):
  M=matrix(n,t,k)*(-1)**t.bit_count()
  A=np.array([[(i in u)*1 for i in range(N)]for u in combinations(range(N),k)])
  P=np.array([(-1)**d/comb(N-k,d)for d in range(k+1)])[k-A@A.T]
  h=np.sum(M*P,axis=1)
  print('D',n,t,k,round(min(h),4),round(max(h),3),sum(h<-.00001),sum((h<-.00001)&(np.diag(M)>0)),round(h.sum(),3))
