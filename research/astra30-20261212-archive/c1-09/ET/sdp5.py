from five import *
import scipy.linalg as la
def mk():
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10).astype('int32')
 N=len(Z);S=sym(5);w=orbits(3)
 E=6**np.arange(2,-1,-1,dtype=np.int32)
 L=6**np.arange(9,-1,-1,dtype=np.int32)
 K=np.full(216,-1,dtype=np.int32)
 U=np.full((len(w),216),-1,dtype=np.int32)
 size=[]
 for j,z in enumerate(w):
  K[z@E]=j
  A=rows(graph(3,z));U[j,A@E]=np.arange(len(A));size.append(len(A))
 t=np.array(size,dtype=np.int32)
 b=np.cumsum(np.r_[0,t*t])
 i=[];j=[]
 D=np.full(6**10,-1,dtype=np.int16)
 for p,a,e in S:
  X=np.take(a,Z[:,e]).astype(np.int32); keys=X@L
  D[keys]=np.arange(N)
  k=K[X[:,:3]@E];m=k>=0;jj=np.flatnonzero(m)
  if not len(jj):continue
  k=k[m];R=X[m];u=U[k,R[:,3:6]@E];v=U[k,R[:,6:9]@E];assert min(u.min(),v.min())>=0
  idx=b[k]+u*t[k]+v
  i.append(idx);j.append(jj)
 inx=np.concatenate(i); cols=np.concatenate(j)
 A=sp.csc_matrix((np.ones(len(inx)),(inx,cols)),shape=(b[-1],N))
 print('PSD',N,b[-1],A.nnz,flush=True)
 np.save('shapes',t);sp.save_npz('flags.npz',A)
 from examples import W,G12
 for G in [W(),G12]:
  n=len(G);R=np.indices([n]*5).reshape(5,-1)
  C=np.array(G);J=np.array([C[R[i],R[j]]for j in range(5)for i in range(j)])
  h=D[L@J];assert h.min()>=0
  sol=np.bincount(h,minlength=N)
  print(n,sum(sol>0),abs(sp.load_npz('five_A.npz')@sol).max(),flush=True)
  np.save('W%d'%n,sol)
def blocks(x):
 n=0
 for k in np.load('shapes.npy'):
  yield x[n:n+k*k].reshape(k,k)
  n+=k*k
def report():
 A=sp.load_npz('flags.npz')
 for x in ['W6','W12','feas_inequality']:
  X=np.load(x+'.npy');T=A@X/X.sum()
  for r,M in enumerate(blocks(T)):
   assert abs(M-M.T).max()<1.e-7
   e=la.eigvalsh(M)
   print(r,len(e),sum(e>1e-8),sum(e<-1e-8),np.round([e.min(),e.max(),np.trace(M),M.sum()],6))
if __name__=='__main__':
 if not os.path.exists('flags.npz'):mk()
 report()
