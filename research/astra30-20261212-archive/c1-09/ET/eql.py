from project6 import *
import sys
def equations(mask):
 J=np.flatnonzero(mask)
 P=np.unique(X[J])
 L=mat(J)
 vals,ind,cnt=np.unique(H.reshape(-1,5,6)[P].ravel(),return_inverse=True,return_counts=True)
 # labels by K5 orbit, role and outgoing hue modulo slot stabilizer
 idx=np.full(len(H),-1,dtype=np.int32)
 idx[vals]=np.arange(len(vals))
 cols=idx[H[L.indices]]
 assert min(cols)>=0
 A=sp.csr_matrix((np.ones(len(cols),dtype=np.int32),cols,L.indptr),shape=(len(J),len(vals)))
 A.sum_duplicates()
 mids=np.unique(np.sort(ind.reshape(-1,6),axis=1),axis=0)
 R=sp.csr_matrix((np.ones(mids.size,dtype=np.int32),mids.ravel(),np.arange(len(mids)+1)*6),shape=(len(mids),len(vals)))
 R.sum_duplicates();T=sp.vstack([A,R]).tocsr()
 return T,J,vals
def save(mask,tag):
 T,J,V=equations(mask)
 print(tag,T.shape,T.nnz,len(J),flush=True)
 with open(tag+'.raw','wb') as f:
  np.array([*T.shape,T.nnz,len(J)],np.int32).tofile(f)
  for a in [T.indptr,T.indices,T.data,J,V]:a.astype('int32').tofile(f)
if __name__=='__main__':
 save(Z,'models')
 core=np.load('core.npy');save((core[X]>0).all(axis=1),'coreeq')
