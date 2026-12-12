import scipy.sparse as sp,numpy as np,collections
A=sp.vstack([sp.load_npz('five_A.npz'),sp.load_npz('C5.npz')]).astype(int).tocsc()
w=list(map(int,open('int5.1000000').read().split()))
scores=[sum(int(A.data[k])*w[A.indices[k]] for k in range(A.indptr[j],A.indptr[j+1])) for j in range(A.shape[1])]
print('scores',min(scores),max(scores),min(k for k in scores if k),scores.count(0),scores[0],sum(scores),flush=True)
z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
print('all zero',scores[np.flatnonzero(z.sum(1)==0)[0]],'required',np.sum(np.load('five_need.npy')&(np.array(scores)>0)),flush=True)
if __name__=='__main__':
 import leafkeys
 leafkeys.prepare()
 keys=[np.base_repr(k,6).zfill(d)for d,name in [(7,'leafkeys'),(8,'C5keys')]for k in np.load(name+'.npy')]
 assert len(set(keys))==len(w)
 with open('commuting-weights.txt','w') as f:
  for k,b in zip(keys,w):
   if b:print(k,b,file=f)
 print(len(keys),sum(1 for i in w if i))
