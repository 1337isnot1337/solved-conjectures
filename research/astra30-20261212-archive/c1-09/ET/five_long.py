from orbit import *
import scipy.sparse as sp, os
from time import time
def prepare():
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
 N=len(Z);S=sym(5)
 key=np.arange(6**7,dtype=np.int32)
 powers=6**np.arange(6,-1,-1,dtype=np.int32)
 words=(key[:,None]//powers)%6
 for p,a,e in S:
  if p[0]!=0 or p[4]!=4:continue
  key=np.minimum(key,np.take(a,words[:,e[:7]])@powers)
 starts=sorted(set(((i,j) for i in range(5) for j in range(5) if i!=j)))
 A=[]
 for i,j in starts:
  p=next(e for p,g,e in S if p[0]==i and p[4]==j)
  A.append(key[Z[:,p[:7]]@powers])
 uniq,inv=np.unique(np.stack(A).ravel(),return_inverse=True)
 Y=sp.csc_matrix((np.ones(N*20), (inv,np.tile(np.arange(N),20))),shape=(len(uniq),N))
 Q=key[(uniq//6)[:,None]*6+np.arange(6)]
 U=np.searchsorted(uniq,Q)
 assert np.all(uniq[U]==Q)
 # use conditional averaging by parent type to get uniform hue
 L=np.unique(U,axis=0)
 row=np.zeros(len(uniq))
 for r in L:
  for i in r: row[i]+=1
 M=sp.csr_matrix((np.ones(L.size),(np.repeat(np.arange(len(L)),6),L.ravel())),shape=(len(L),len(uniq)))
 roots=np.asarray((M>0).astype(int).T@np.arange(len(L)))
 B=6*Y-sp.diags(row)@((M>0).astype(int)@Y)[roots]
 good=np.ones(len(uniq),bool);good[L[:,0]]=False
 B=B[good].tocsr()
 B.eliminate_zeros()
 need=np.array([bell(graph(5,z)) for z in Z])
 print('variables constraints need',N,B.shape,B.nnz,sum(need),flush=True)
 sp.save_npz('five_A.npz',B);np.save('five_need.npy',need)
 return B,need
if __name__=='__main__':
 if os.path.exists('five_A.npz'): A,need=sp.load_npz('five_A.npz'),np.load('five_need.npy')
 else:A,need=prepare()
 for mode in ['inequality']:
  if mode=='all':need=np.ones(len(need),bool)
  N=len(need); start=time()
  # nonzero solution with positive mass on each requested orbit
  p=linprog(np.ones(N),A_eq=A,b_eq=np.zeros(A.shape[0]),bounds=np.stack([need.astype(float),np.full(N,np.inf)],axis=1),method='highs-ipm',options={'threads':1,'time_limit':4000,'disp':True,'run_crossover':'off'})
  print(mode,time()-start,p.success,p.fun,p.message,flush=True)
  if p.success:
   print('max error',np.abs(A@p.x).max(),p.x.max(),flush=True);np.save('feas_'+mode,p.x)
  else:break
