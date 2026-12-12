import numpy as np,scipy.sparse as sp
from time import time
f='faceB'
h=np.fromfile(f+'.raw',np.int32)
n,m,nz,s=h[:4];r=5+n
T=sp.csr_matrix((h[r+nz:r+2*nz],h[r:r+nz],h[4:r]),shape=(n,m))
A=T.T.tocsr()
with open('rev.raw','wb')as ff:
 for v in [[m,n,nz,s],A.indptr,A.indices,A.data]:np.array(v,np.int32).tofile(ff)
