from b9 import *
M=sp.load_npz("coarse1.npz").tocsr()
M.sort_indices()
# Dedupe, scale
V=set();ix=[]
for i in range(M.shape[0]):
 row=M.getrow(i)
 if not row.nnz:continue
 a=row.indices.tobytes(),(row.data/row.data[0]).round(6).tobytes()
 if a in V:continue
 V.add(a);ix.append(i)
B=M[ix];s=np.sqrt(B.multiply(B).sum(1).A.ravel());s/=s.mean()
A=sp.diags(1/s)@B
stamp('A',M.shape,A.shape,A.nnz)
def cert(w):
 S=w/s;score=B.T@S
 stamp('score',score.min(),score.max(),abs(S).max())
 if score.min()>1e-6:
  S/=score.min()
  u=np.zeros(M.shape[0])
  for q in (1,2,5,10,25,50,100,250,500,1000,10000):
   u[ix]=np.rint(S*q)
   z=M.T@u
   if z.min()>0:
    stamp('integer',q,'nz',np.count_nonzero(u),'max',abs(u).max(),'score',z.min(),z.max())
    np.save('cert1.npy',u.astype(np.int64));return True
 return False
if __name__=='__main__':
 # seek strict feasibility, y unconstrained
 res=opt.linprog(np.zeros(A.shape[0]),A_ub=-A.T,b_ub=-np.ones(A.shape[1]),bounds=(None,None),method='highs-ipm',options={'disp':True,'time_limit':800,'presolve':True,'run_crossover':'off'})
 stamp(res.message)
 if res.x is not None:cert(res.x)
