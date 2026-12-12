from g6 import *
from time import time
W=np.load('plus.npy');C=np.fromfile('support.dat',dtype=np.int32).reshape(-1,len(X))
extra=(W[X]>0).all(axis=1)
Z=C.sum(axis=0)>0
def mat(j):
 n=len(j)
 col=X[j].astype(np.int32)[:,:,None]*30+F[U[j]]
 S=sp.csr_matrix((np.ones(n*30),col.ravel(),np.arange(n+1,dtype=np.int32)*30),shape=(n,30*sz))
 return S
def mapr():
 u=np.arange(30*sz)
 E=sp.csr_matrix((1./np.bincount(H,minlength=len(u))[H],(u,H)),shape=(len(u),len(u)))
 p=sp.csr_matrix((np.ones(len(u)),(u,u//6)),shape=(len(u),len(u)//6))
 return E,p
def normal():
 print('supports',sum(Z),sum(extra),sum(W>0),flush=True)
 t=time()
 L=mat(np.flatnonzero(Z))
 E,p=mapr()
 T=(L-(L@p)@p.T/6.)@E
 I=sp.csr_matrix((np.ones(len(H)),(H,np.arange(len(H)))),shape=(len(H),len(H)))
 A=(T@I).tocsr()
 A.eliminate_zeros();A=A[:,np.repeat(W>0,30)].tocsr()
 print('check',A.shape,A.nnz,abs(A.T@C[:,Z].T).max(),round(time()-t,1),flush=True)
 sp.save_npz('A6Z.npz',A)
 J=(A@A.T).toarray()
 from scipy.linalg import eigh
 e,v=eigh(J,driver='evd',overwrite_a=True)
 k=sum(e<1.e-7)
 print('rk',len(e)-k,k,'eigs',e[k:k+6],e[-3:],round(time()-t,1),flush=True)
 B=(v[:,k:]/e[k:])@v[:,k:].T
 np.save('proj6',B)
 print('proj error',np.linalg.norm((A.T@(B@(A@np.ones(A.shape[1]))))),round(time()-t,1),flush=True)
if __name__=='__main__':
 g=np.fromfile('allsix.scores')
 print('in/out',sum((g<-1.e-8)&Z),sum((g<-1.e-8)&~Z),np.min(g[~Z]), np.max(g[Z]),flush=True)
 normal()
