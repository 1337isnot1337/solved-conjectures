from project6 import *
import sys
def peel(sub,keepZ=True,verbose=True):
 current=np.flatnonzero(sub|Z if keepZ else sub)
 deleted=[]
 while True:
  j=X[current].astype(np.int32)
  co=j[:,:,None]*30+F[U[current]]
  colors=np.bincount(H[co].ravel(),minlength=30*sz)[H].reshape(-1,5,6)>0
  p=colors.any(axis=(1,2))&(~colors).any(axis=(1,2))
  rem=p[j].any(axis=1)
  if verbose:print(len(current),sum(p),sum(rem),end=' / ',flush=True)
  if not rem.any():break
  deleted.append((current[rem],p,colors))
  current=current[~rem]
 if verbose:print()
 return current,deleted
if __name__=='__main__':
 g=np.fromfile(sys.argv[1]+'.scores')
 for c in [.001,.005,.01,.02,.05,.1,.2,.4,1.]:
  idx,z=peel(g<c,True,False)
  print(c,sum(g<c),len(idx),sum(~Z[idx]),len(z),np.unique(X[idx]).size,'delta',round(min(g[idx][~Z[idx]],default=0),5),flush=True)
