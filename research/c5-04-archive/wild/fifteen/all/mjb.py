from setup import *
import cvxpy as cp
from itertools import product
def mapmasks():
 V=np.loadtxt('masks',dtype=int)
 v=np.arange(2048)
 code=np.zeros_like(v)
 for w in v:
  i,j,k=w&1,(w>>1)&1,(w>>2)&1
  u=(w>>3)&15;z=w>>7
  if i<j:
   i,j=j,i
   f=lambda u:(u&9)+2*((u>>2)&1)+4*((u>>1)&1)
   z,u=f(z),f(u)
  c=list((x,y,r)for x,y,r in product(range(2),repeat=3)if x>=y).index((i,j,k))
  # X holds matrices interleaved Q,R in row-major
  code[w]=c*512+u*16+z
 return V,code
def collect(Ms,probs,conditions,mode=1):
 Y=cp.hstack([cp.vec(M,order="C")for pair in Ms for M in pair])
 J=np.load('../red.npz')
 s,W,b=J['s'],J['W'],J['b']
 n=W.shape[1]
 y=cp.Variable(n)
 axis=np.array([.23**A[i]*.105**B[i]for i in s])
 T=np.zeros((N,n+1))
 T[s]=np.column_stack([b,W])
 # scaled monomials to keep equalities sparse
 syn=np.zeros(N)
 syn[s]=axis
 if mode:
  nums=cp.Variable(len(s),nonneg=True)
  conditions.append(cp.multiply(1/axis,W@y+b)==nums)
  ts=np.full(N,-1,int);ts[s]=np.arange(len(s))
 else:
  pick=set()
 print('caps',len(s),W.shape,flush=True)
 V,code=mapmasks()
 p=[];z=[];r=[];ids=[];sc=[];r2=[];r3=[];r4=[];r5=[]
 seen=set()
 for ell,k,i in V:
  if not ell in (1,2) or B[i]>2:continue
  t=15 if ell==1 else 18
  if k>>7==0 or not(k&120):continue
  def flip(x):
   return x&9|2*(x>>2&1)|4*(x>>1&1)
  a,b,e,A0,D0=k&1,k>>1&1,k&4,k>>3&15,k>>7
  if (a,b,A0,D0)>min((b,a,flip(A0),flip(D0)),(a,b,D0,A0),(b,a,flip(D0),flip(A0))):continue
  cols=np.nonzero(np.arange(2048)&k==k)[0]
  ix,counts=np.unique(code[cols]+(ell-1)*256,return_counts=True)
  sig=tuple(zip(ix,counts))
  if sig in seen:continue
  seen.add(sig)
  p.extend([len(ids)]*len(ix));z.extend(ix);r.extend(counts)
  ids.append(i)
 Ymap=sp.coo_matrix((r,(p,z)),shape=(len(ids),Y.shape[0])).tocsr()
 cls=grph(4)
 hc=Counter(pr[i]for i in range(32768)if pr[i]>=0 and B[pr[i]]<=2)
 for i,t in hc.items():
  for j,(q,_)in enumerate(cls):
   if q[i]:r2.append(len(r4));r3.append(j);r5.append(int(q[i])/t)
  r4.append(i)
 Pmap=sp.coo_matrix((r5,(r2,r3)),shape=(len(r4),len(cls))).tocsr()
 full=np.r_[ids,r4].astype(int)
 rhs=cp.hstack([Ymap@Y,Pmap@probs])
 if mode:
  conditions.extend([rhs==cp.multiply(syn[full],nums[ts[full]])])
 else:
  U=np.unique(full);rev=np.full(N,-1,int);rev[U]=np.arange(len(U))
  shared=cp.Variable(len(U),nonneg=True)
  from scipy.linalg import svd
  ar=T[U,1:]/syn[U,None]
  R,f,V=svd(ar,full_matrices=True)
  red=R[:,f.size and np.sum(f>1.e-9):].T
  print("spectrum",ar.shape,red.shape,flush=True)
  conditions.extend([rhs==shared[rev[full]]])
  if len(red):conditions.extend([red@cp.multiply(1/syn[U],shared)==red@(T[U,0]/syn[U])])
  conditions.append(y==0)
 if mode>1:
  ps=pickle.load(open('../psds.pkl','rb'))
  for sh,m,R in ps:
   tri,tu=np.tril_indices(m)
   Z=cp.Variable((m,m),symmetric=True)
   conditions.extend([Z>>0,cp.multiply(np.where(tri==tu,1.,np.sqrt(2)),Z[tri,tu])==R[:,1:]@y+R[:,0]])
 print('joins',len(ids),len(r4),len(set(full)),time.process_time(),flush=True)
 return y,T

