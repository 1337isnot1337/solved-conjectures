from lift import *
def impose(p,c,cons):
 import cvxpy as cp
 E,S,Q,F,r,K,_,dims=lift()
 l=cp.Variable(nn)
 b=(Q@c)
 U=np.nonzero(S>0)[0]
 wi=np.ones(len(S))
 wi[U]=24*(1+np.array([B[t]for t in S[U]]))
 wi[:410]=.3
 T=sp.coo_matrix((np.ones(len(U)),(U,S[U])),shape=(len(S),p.shape[0])).tocsr()
 A=sp.diags(wi)@E
 cons.extend([sp.csr_matrix(A)@l==cp.multiply(wi,b+T@p),F@l>=-r])
 w=K@l
 j=0
 for n in dims:
  Y=cp.Variable((n,n),symmetric=True)
  row,z=np.tril_indices(n)
  cons.extend([Y>>0,cp.multiply(np.where(row==z,1,np.sqrt(2)),Y[row,z])==w[j:j+len(row)]])
  j+=len(row)
 return l
