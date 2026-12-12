import numpy as np
import clarabel as cb
from scipy import sparse

class Rows:
 def __init__(self):
  self.idx=[];self.val=[];self.r=[0]
 def append(self,v):
  j=np.flatnonzero(v).astype(np.int32)
  self.idx.append(j);self.val.append(v[j]);self.r.append(self.r[-1]+len(j))
 def extend(self,x):
  for v in x:self.append(v)
 def __len__(self):return len(self.idx)
 def matrix(self,n):
  if not self.idx:return sparse.csr_matrix((0,n))
  return sparse.csr_matrix((np.concatenate(self.val),np.concatenate(self.idx),np.asarray(self.r,dtype=np.int32)),shape=(len(self.idx),n))
class Sq(Rows):
 def __init__(self):
  super().__init__()
  self.labels=[]
 def append(self,arg):
  name,Q=arg
  n=len(Q);self.labels.append((name,n,len(self.idx)))
  for i in range(n):
   for j in range(i+1):super().append(Q[j,i]*(1 if i==j else 2**.5))
class System:
 def __init__(self,D):
  self.one=np.zeros(D+1);self.one[0]=1;self.d=1
  self.eq=Rows();self.ge=Rows();self.psd=Sq()
  self.names=[];self.aux={}
 def mat(self,n,name):
  a=np.zeros((n,n,len(self.one)))
  for i in range(n):
   for j in range(i+1):
    self.names.append((*name,i,j))
    a[i,j,self.d]=a[j,i,self.d]=1
    self.d+=1
  return a
 def var(self,name):
  self.names.append(name)
  v=np.zeros_like(self.one);v[self.d]=1;self.d+=1
  return v
 def optimize(self,tar,verbose=False):
  cones=[]
  if len(self.eq):cones.append(cb.ZeroConeT(len(self.eq)))
  if len(self.ge):cones.append(cb.NonnegativeConeT(len(self.ge)))
  labels=self.psd.labels
  for name,n,b in labels:cones.append(cb.PSDTriangleConeT(n))
  W=sparse.vstack([u.matrix(self.d)for u in (self.eq,self.ge,self.psd)],format='csc')
  P=sparse.csc_matrix((self.d-1,self.d-1));cfg=cb.DefaultSettings()
  cfg.verbose=verbose;cfg.max_threads=1;cfg.tol_gap_abs=1e-8;cfg.tol_feas=1e-8
  solver=cb.DefaultSolver(P,-tar[1:self.d],-W[:,1:],W[:,0].toarray().ravel(),cones,cfg)
  sol=solver.solve()
  self.z=np.array(sol.z);self.dual={};self.sol=sol;self.primal=np.zeros_like(self.one);self.primal[:self.d]=np.r_[1.,sol.x]
  for name,n,b in labels:
   b+=len(self.eq)+len(self.ge)
   r=np.zeros((n,n))
   for i in range(n):
    for j in range(i+1):r[i,j]=r[j,i]=self.z[b]/(1 if i==j else 2**.5);b+=1
   self.dual[name]=r
  return -sol.obj_val

