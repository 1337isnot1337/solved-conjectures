from newt import *
from sdp5 import blocks
import scipy.linalg as la,sys
M=sp.load_npz('flags.npz').tocsr()
P=[]
for A in blocks(M@W):
 v=la.null_space(A)
 P.append(v@v.T)
def test(tag):
 g=np.fromfile(tag+'.scores')
 b=(np.fromfile('danger.npy',offset=128,dtype=np.int64)[X]==0).any(1)
 t=np.where(b,.01,.00001)
 d=6./(600./np.bincount(X.ravel())[X]).sum(1)
 e=np.maximum(0,t-g)*d;e[Z]=0
 print('dual',e.sum(),e[b].sum())
 a=np.bincount(X.ravel(),weights=np.repeat(e,6),minlength=6222)
 u=0
 for i,(p,H) in enumerate(zip(P,blocks(M@a))):
  e=la.eigvalsh(p@H@p)
  print(i,round(H.sum(),2),np.round([e.min(),e.max(),np.trace(p@H@p),np.linalg.norm(e[e<0])],4),sum(e<-.001))
  u+=np.linalg.norm(e[e<0])**2
 print('square norm',u)
if __name__=='__main__':test('safe')
