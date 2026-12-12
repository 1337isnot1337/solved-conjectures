from sub import *
def matrix():
 X=arrays(8);L=sp.load_npz("lin8.npz")
 @cache
 def table(a,b,c):
  return 0
 E=(0,1,3,2,7,5) # order of 01,02,12,03,13,23 for (1,x^-1,y,z^-1)
 oset=[pts(p,E)for p in O]
 m=max(code(X,t).max()for t in oset)
 # select at most 2 of the 4 orientations by symmetry x,z
 act={};B=[]
 for j,t in enumerate(oset):
  w=code(X,t)
  K=np.array([act.setdefault(red(tuple(h)),len(act))for h in X[:,t]])
  B.append((K,np.arange(len(K))))
 G=sp.csr_matrix((np.ones(len(X)*4),(np.concatenate([w for w,j in B]),np.tile(np.arange(len(X)),4))))
 from collections import defaultdict
 roots=defaultdict(list)
 for h,i in act.items():roots[rooted(h,4)].append((h,i))
 # rows are masses of unoriented S3 classes of labeled K4.
 rows=[]
 for z in roots.values():
  h,j=z[0]
  for g,i in z[1:]:
   # orbit sizes equal by re-root
   rows.append(G[i]-G[j])
 H=sp.vstack(rows,format='csr')
 stamp('k4',G.shape,H.shape,len(roots),H.nnz)
 # dedup
 M=sp.vstack([H,L],format='csr');M.sum_duplicates();M.eliminate_zeros();M.sort_indices()
 a=set();sel=[]
 for i in range(M.shape[0]):
  I,J=M.indptr[i:i+2];v=M.data[I:J]
  if not len(v):continue
  k=(M.indices[I:J].tobytes(),np.rint(v/v[0]*100000).astype(np.int32).tobytes())
  if k not in a:a.add(k);sel.append(i)
 M=M[sel]
 stamp('final',M.shape,M.nnz)
 sp.save_npz('quad.npz',M)
if __name__=='__main__':matrix()
