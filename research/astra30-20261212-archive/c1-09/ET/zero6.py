from newt import *
from scipy.sparse.linalg import splu
def fit(file='safe.dat',name='zero',tol=.0005):
 y=pr(np.fromfile(file));L=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 bad=(L[X]==0).any(axis=1)
 active=Z.copy();start=time()
 for j in range(30):
  g=score(y)
  err=max(abs(g[active]))
  low=min(g[~active])
  print('j',j,'t',round(time()-start,1),'N',sum(active),'err %.5g low %.6g neg %d weak %d minbad %.5g max %.4g'%(err,low,sum((g<0)&~active),sum((g<tol)&~active),min(g[bad]),max(g)),flush=True)
  y.tofile(name+'.dat');g.tofile(name+'.scores');np.save(name+'active',active)
  if low>tol*.1 and err<1.e-9:break
  if active.sum()>12500:break
  active|=g<tol
  J=np.flatnonzero(active)
  A=form(J)
  l=1./np.sqrt(.01+A.power(2).sum(1).A1)
  A=sp.diags(l)@A
  K=(A@A.T).tocsc();print(len(J),A.nnz,K.nnz,flush=True)
  K+=sp.eye(len(J),format='csc')*1.e-9
  R=splu(K,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options={'SymmetricMode':True})
  print('factor',R.nnz,round(time()-start,1),flush=True)
  for _ in range(3):
   r=R.solve(l*g[J])
   dy=(A.T@r)[H]*weights
   y-=dy;g=score(y)
   if np.linalg.norm(g[J])<1.e-10:break
  del R
if __name__=='__main__':fit()
