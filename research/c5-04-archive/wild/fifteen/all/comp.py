from setup import *
from g import grams
import scipy.linalg as la
def build():
 B0=sp.load_npz('basis4.npz');eq=sp.load_npz('eq4.npz')
 rand=np.random.default_rng(139).standard_normal((B0.shape[1],5))
 q=la.qr(eq.toarray().T,mode='economic')[0]
 Y=B0@(rand-q@(q.T@rand))
 c=np.array([.230769**a*.104895**b for a,b in zip(A,B)])
 known=np.load('ipmall.npy')[:N]
 print('sizes',B0.shape,B0.nnz,eq.shape,eq.nnz,flush=True)
 out=[]
 for sh,n,G in grams():
  raw=G@c
  diag=np.abs(np.diag(raw.reshape(n,n)))
  d=1/np.sqrt(np.maximum(1e-14*diag.max(initial=1.),diag))
  L=(G@Y).reshape(n,n,-1)*d[:,None,None]*d[None,:,None]
  r=L.reshape(n,-1)
  qq,rr,jj=la.qr(r.T,mode='economic',pivoting=True)
  vals=np.abs(np.diag(rr));rank=(vals>1.e-8*max(vals.max(initial=0),.00001)).sum()
  if rank==0:continue
  idx=jj[:rank]
  a,b=np.tril_indices(rank)
  x,y=idx[a],idx[b]
  H=G[x*n+y].tocsr()
  mult=np.where(x==y,1.,np.sqrt(2.))*d[x]*d[y]
  K=(sp.diags(mult)@H@B0).tocsr();K.data[np.abs(K.data)<1.e-13]=0.;K.eliminate_zeros()
  M=(G@known).reshape(n,n)*d[None,:]*d[:,None]
  eig=la.eigvalsh(M[np.ix_(idx,idx)])
  out.append((sh,int(rank),K))
  print(len(out),sh,n,rank,K.nnz,round(eig[0],6),round(eig[-1],5),round(time.process_time(),1),flush=True)
 print('summary',len(out),sum(m*(m+1)//2 for sh,m,H in out),sum(H.nnz for sh,m,H in out))
 pickle.dump(out,open('blocks.pkl','wb'))
if __name__=='__main__':build()
