from setup import *
from operator import or_
from functools import reduce
import scipy.linalg as la
from fractions import Fraction
def red(cap=4):
 sel=[i for i in range(N)if B[i]<=cap]
 rows=[];seen=set()
 def put(row):
  z=tuple(sorted((int(j),int(x))for j,x in row.items()if x))
  if not z or z in seen:return
  seen.add(z);rows.append((dict(z),0))
 for (i,t),row in ex.items():
  if B[i]+t>cap:continue
  c=Counter(row);c[i]-=(105,525)[t];put(c)
  masks=np.asarray(sets[t])
  for v in range(15):
   c=Counter(row[(masks&(1<<v))!=0]);c[i]-=(21,210)[t];put(c)
 for k,t,i,a,*z in read('rows'):
  if B[i]+t<=cap:put(dict(zip(z[::2],z[1::2])))
 info=lambda i:(reduce(or_,P[i],0).bit_count(),B[i],len(P[i]),i)
 piv={}
 for r,h in rows:
  i=max(r,key=info)
  if i not in piv or len(r)<len(piv[i]):piv[i]=r
 assert 0 not in piv
 print('rows',len(rows),'piv',len(piv),'free',len(sel)-len(piv),time.process_time(),flush=True)
 # Sparse triangular substitution (implicit constant variable is column zero)
 keys=sorted(set(sel)-piv.keys())
 scales=np.array([(.23**A[i]*.105**B[i])for i in range(N)])
 d=sp.lil_matrix((N,len(keys)),dtype=float)
 for i,j in enumerate(keys):d[j,i]=scales[j]
 idx={j:k for k,j in enumerate(keys)}
 coords=[None]*N
 for j in sorted(sel,key=info):
  if j not in piv:
   coords[j]={idx[j]:scales[j]};continue
  r=piv[j];c=Counter()
  for k,v in r.items():
   if k==j:continue
   for col,val in coords[k].items():c[col]+=(-v/r[j])*val
  c={k:v for k,v in c.items()if abs(v)>1.e-12*scales[j]}
  coords[j]=c;d.rows[j]=list(c);d.data[j]=list(c.values())
 d=d.tocsr()
 M,_=mat(rows,N)
 R=M@d
 print('matrix',d.shape,d.nnz,R.nnz,time.process_time(),flush=True)
 norm=np.linalg.norm if False else lambda A:np.sqrt(A.multiply(A).sum(axis=1).A1)
 u=norm(R)
 R=R[u>1e-9]
 R=(sp.diags(1/norm(R))@R).tocsr() if R.shape[0]else R
 R.data[abs(R.data)<1.e-9]=0.;R.eliminate_zeros()
 nz=np.unique(R.indices)
 print('residual',R.shape,R.nnz,nz.size,flush=True)
 if len(nz):
  M=R[:,nz].toarray()
  z,b,q=la.qr(M.T,pivoting=True,mode='economic')
  k=sum(np.abs(np.diag(b))>1.e-8)
  AA=R[q[:k]]
  print('rank',k,len(keys)-k-1,time.process_time(),flush=True)
 else:AA=R
 sp.save_npz('basis%d.npz'%cap,d)
 sp.save_npz('eq%d.npz'%cap,AA)
 np.save('idx%d.npy'%cap,np.array(keys))
if __name__=='__main__':red(*map(int,sys.argv[1:]))
