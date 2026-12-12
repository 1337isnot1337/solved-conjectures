from psdres import *
import sharpen as sh
import scipy.linalg as la
J=np.flatnonzero(Z)
R=mat(J)
A=sh.A;B=sh.B
D=sp.csr_matrix((np.ones(6*len(J)),X[J].ravel(),np.arange(len(J)+1)*6),shape=(len(J),sz))
def core():
 H=np.random.default_rng(39).normal(size=(len(J),28))
 V=la.orth(H-B@(A@(A.T@H)),rcond=1.e-7)
 print('dim',V.shape,la.norm(A.T@V))
 O=D.T@V;print('image',la.svdvals(O))
 T=M@O;c=0;L=[];G=[]
 for i,Q in enumerate(blocks(M@W)):
  n=len(Q)
  x=T[c:c+n*n].T.reshape(-1,n,n);c+=n*n
  p=P[i]
  y=p@x@p
  L.append(y.reshape(len(V.T),-1).T)
  S=la.orth(np.column_stack([Q]+list(x)),rcond=1.e-7)
  G.append(np.eye(n)-S@S.T)
  print(i,round(np.trace(np.eye(n)-p)),len(S.T),round(la.norm(y),6))
 print('need',la.svdvals(np.vstack(L)))
 np.save('projK',np.concatenate([a.ravel() for a in G]));np.save('ker6',V)
if __name__=='__main__':core()
