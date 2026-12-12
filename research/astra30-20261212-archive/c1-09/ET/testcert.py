from richproj import *
import flint
from math import gcd,lcm
def piv(A,r=None):
 _,q,p=la.qr(A,mode='economic',pivoting=True)
 if r is None:r=sum(abs(q.diagonal())>1.e-7)
 return p[:r]
def matrix(M):
 return flint.fmpz_mat(np.array(M,dtype=np.int64).tolist())
def exacti(M):
 F=matrix(M).inv()
 return F.numer_denom()
def prep():
 for i,H in enumerate(T):
  u=piv(H);n=len(u)
  if n==0:continue
  A=matrix(H[u][:,u])
  F=A.inv()*matrix(H[u])
  h,d=F.numer_denom()
  print(i,n,np.max(abs(np.array(h.tolist(),dtype=np.int64))),d)
 B=A0[:,W>0].T.toarray()
 R=piv(B);K=piv(B[:,R].T)
 print('rank',len(R))
 b=matrix(B[K][:,R])
 print('det',b.det(),flush=True)
 t=b.inv();h,d=t.numer_denom()
 print('leaf denominator',d,'nnz',sum(k!=0 for k in h.entries()),flush=True)
A0=A
if __name__=='__main__':prep()
