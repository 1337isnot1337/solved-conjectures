from prof import *
import scipy.sparse as sp
import scipy.optimize as so
f=np.load('pr.npz')
P,K=f['P'],f['K']
rev=np.array([indices[b,a,e,d,c]for a,b,c,d,e in types])
rot=P[:,rev]
select=np.full(len(P),2)
for j in range(len(types)):select[P[:,j]!=rot[:,j]]=P[P[:,j]!=rot[:,j],j]>rot[P[:,j]!=rot[:,j],j]
P=P[select>0]
assert (success(P)==success(P[:,rev])).all()
pairs=[(i,j)for i,j in it.combinations_with_replacement(range(len(types)),2)if (i,j)<=tuple(sorted((rev[i],rev[j])))]
rhs=[];q=[]
for i,j in pairs:
 k,l=sorted((int(rev[i]),int(rev[j])))
 A=P[:,i]*(P[:,j]-(i==j))//(1+(i==j))
 B=K[:,i,j]
 if (i,j)!=(k,l):
  A+=P[:,k]*(P[:,l]-(k==l))//(1+(k==l))
  B=B+K[:,k,l]
 if A.any()or B.any():
  rhs.append(B/100100)
  q.append(sp.csr_matrix(A))
eps=sp.vstack(q,format='csr')
R=np.array(rhs)
print('model',eps.shape,eps.nnz,flush=True)
def solve(sc,mi=None,ma=None):
 n=len(P)
 bounds=[(0,None)]*n+list(zip(np.zeros(len(cycles)) if mi is None else mi,[None]*len(cycles)if ma is None else ma))
 rows=sp.vstack((sp.hstack((eps,-R)),sp.csr_matrix(np.r_[np.zeros(n),np.ones(len(cycles))])))
 b=np.r_[np.zeros(len(rhs)),105]
 obj=np.r_[sc,np.zeros(len(cycles))]
 z=so.linprog(obj,A_eq=rows,b_eq=b,bounds=bounds,method='highs-ds',options={'presolve':False,'threads':1})
 print('solver',z.status,z.fun,flush=True)
 if z.status:print(z.message);return
 print('cycles',z.x[n:].round(2),flush=True)
 I=np.flatnonzero(z.x[:n]>1e-7)
 print('nonzero',len(I))
 np.savez('sol',X=z.x[I],J=I,dual=z.eqlin.marginals)
 return z
if __name__=='__main__':
 print(len(P),np.sum(success(P)),flush=True)
 z=solve(success(P))

