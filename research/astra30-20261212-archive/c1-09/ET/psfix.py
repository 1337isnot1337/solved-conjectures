from pairsc import *
from g6 import gamma_matrix,H,I,iv,c
from scipy.sparse import csr_matrix
E=csr_matrix((1./np.bincount(H,minlength=len(H))[H],(np.arange(len(H)),H)),shape=(len(H),len(H)))
Q=csr_matrix((np.ones(len(H)),(np.arange(len(H)),np.arange(len(H))//6)),shape=(len(H),len(H)//6))
def lp6(tag='cs20123'):
 g=np.load(tag+'.npy')
 h=g[X].sum(1);Z=(N[X]>0).all(axis=1)
 a=(h<2)&~Z
 en=N==0;idx=np.flatnonzero(a)
 start=time()
 for L in range(5):
  G=func(idx,en);c0=G.shape[1]
  D=csr_matrix((np.repeat(en[X[idx]].ravel(),5).astype(float), (X[idx].astype('int32')[:,:,None]*30+__import__('g6').F[U[idx]]).ravel(),np.arange(len(idx)+1)*30),shape=(len(idx),len(H)))
  D=(D-D@Q@Q.T/6.)@E
  G=sp.hstack([G,D],format='csr');G.eliminate_zeros()
  ind=np.unique(G.indices);G=G[:,ind]
  print('size',G.shape,G.nnz,'zeros',sum(G.getnnz(1)==0),flush=True)
  res=linprog(np.zeros(len(ind)),A_ub=-G,b_ub=h[idx]-.02,bounds=(-3,3),method='highs-ds',options={'threads':1,'time_limit':300,'disp':False,'presolve':True})
  print('res',res.success,round(time()-start,2),res.message,flush=True)
  if not res.success:break
  print('w',max(abs(res.x)),flush=True)
  break
if __name__=='__main__':lp6()
