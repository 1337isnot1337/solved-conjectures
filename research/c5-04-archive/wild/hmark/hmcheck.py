from hprog import *
import sys
def get(C,check=True):
 v=np.fromfile('K%d.raw'%C.base,dtype=np.float64).reshape(-1,11,11)
 z=v[0]
 if check:
  print('base',C.base,'type',z.sum(),'asym',abs(z-z.T).max(),'trace',z.trace())
  for t,q in [(3,0),(3,3)]:
   A=C.view(t,q)
   w=np.asarray([C.depth(p)for p in A],float)
   i=1 if not q else 1+len(C.view(3,0))
   M=v[i:i+len(A)]
   y=w@M.reshape(len(w),-1)/sum(w)
   e=np.max(np.abs(y-z.ravel()))
   print('test',t,q,len(w),e,'range',M.sum(axis=(1,2)).min(),M.sum(axis=(1,2)).max())
   assert e<1e-11
 return v
if __name__=='__main__':
 Z=[]
 for s,L in [(2,2),(8,4)]:
  C=Cases(s,L);v=get(C)
  Z.append(v[0])
 P=Z[0]*39+Z[1]*39*38
 print('raw',P.sum(),P[0].sum(),P[0,0])
 from nocat import trans
 from esig39 import atomcell
 K=np.tensordot(trans(9,3,3)[1][1],np.stack([atomcell(39,9,(4,)+(2,)*8,3,3,l)for l in range(4)]),axes=1)
 print('max diff',abs(K-P).max())
 assert abs(K-P).max()<1e-10

