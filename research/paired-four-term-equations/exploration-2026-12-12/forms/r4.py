import numpy as np
from scipy.sparse.linalg import LinearOperator,eigsh
from scipy import sparse as sp
def setup(q,b):
 idx=np.arange(q)
 D=sp.csr_matrix((np.ones(q),(idx,b*idx%q)),shape=(q,q))
 S=sum([sp.csr_matrix((np.ones(q),(idx,(idx-j)%q)),shape=(q,q))for j in range(b)])
 P=(sp.eye(q)-sp.csr_matrix((np.ones(q),(idx,(-idx-b+1)%q)),shape=(q,q)))/2
 return sp.eye(q)+P@S.T@(sp.eye(q)+2/b*(D+D.T))@S@P,P
def trial(q,b):
 A,P=setup(q,b)
 e,v=eigsh(A,k=1,which='SA',tol=1e-5,v0=np.random.default_rng(17).standard_normal(q))
 x=P@v[:,0];x/=abs(x).max()
 print(b,q,e[0],flush=True)
 if e[0] < -1e-8:
  for D in [1,2,3,4,5,6,7,8,9,10,12,16,20,24,32,40,60,100,200,500,1000,5000]:
   y=np.rint(x*D).astype(np.int64)
   z=sum(np.roll(y,i)for i in range(b))
   r=b*(y@y+z@z)+4*z@z[b*np.arange(q)%q]
   if r<0:
    print('CERT',D,r,y@y,z@z,z@z[b*np.arange(q)%q],flush=True)
    np.savetxt(f'cert{b}-{q}',y,fmt='%d')
    break
  return True
 return False
for q in [5,20,80,320,1280,5120]:
 if trial(q,4):break
for q in range(4,min(q,352),4):
 if 'cert' in globals():break
 if trial(q,4):break
