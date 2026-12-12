from cface import *
A=sp.vstack(matrices()[:2],format='csr').astype(np.int32)
Y=np.load('faceciy.npy');G=np.load('facecig.npy')
T=np.load('faceT.npy');W=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10)
print('min outside',min(G[~T]),'max in',max(abs(G[T])),'cap',max(abs(Y)),flush=True)
print('patterns',[(''.join(map(str,W[i])),round(G[i],4))for i in np.flatnonzero((~T)&N)[:10]])
L=A[:,T].T.tocsr();print(L.shape,L.nnz,np.max(abs(L.data)),np.min(L.getnnz(1)),flush=True)
with open('cm5.raw','wb')as f:
 np.array([*L.shape,L.nnz,len(G[T])],dtype=np.int32).tofile(f)
 for a in [L.indptr,L.indices,L.data]:a.astype(np.int32).tofile(f)
