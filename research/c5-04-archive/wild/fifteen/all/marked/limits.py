from lift import *
def price(j=49,normal=1,mode=1):
 E,S,Q,F,r,K,cones,dims=lift()
 J=E.copy()
 for t in set(S):
  if not t:continue
  i=np.flatnonzero(S==t)
  if t==j:c=J[i[0]].copy()
  J[i]-=J[i[0]].copy()
 if normal:
  A=sp.hstack([sp.csr_matrix(J),-Q],format='csr')
  m=np.flatnonzero(J.any(axis=1)|Q.any(axis=1));A=A[m]
  L=sp.vstack([A,sp.csr_matrix(np.r_[np.zeros(nn),np.ones(5)])],format='csc')
  b=np.r_[np.zeros(A.shape[0]),1.]
  if mode>1:
   d=np.eye(5)[mode-2]
   L=sp.vstack([L,sp.hstack([sp.csr_matrix((5,nn)),sp.eye(5)])],format='csc')
   b=np.r_[b,d]
 C=sp.block_diag((F,sp.eye(5)),format='csr')
 H=sp.hstack([K,sp.csr_matrix((K.shape[0],5))])
 W=sp.vstack([L,-C,-H],format='csc')
 z=np.r_[b,r,np.zeros(5+K.shape[0])]
 opt=cb.DefaultSettings();opt.max_threads=1;opt.max_iter=100;opt.verbose=False
 opt.static_regularization_constant=2.e-8
 opt.tol_feas=1.e-8;opt.tol_gap_abs=1.e-8
 P=sp.csc_matrix((nn+5,nn+5))
 x=cb.DefaultSolver(P,-np.r_[100*c,np.zeros(5)],W,z,[cb.ZeroConeT(len(b)),cb.NonnegativeConeT(len(r)+5)]+cones,opt).solve()
 print('price',j,mode,x.status,round(x.r_prim,9),-x.obj_val/100*50050,np.array(x.x[-5:]).round(4),time.process_time(),flush=True)
if __name__=='__main__':
 for i in range(1,7):price(mode=i)

