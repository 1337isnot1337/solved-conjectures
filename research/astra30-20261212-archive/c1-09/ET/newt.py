from sharpen import *
from scipy.sparse.linalg import cg,LinearOperator
import ctypes
cc=ctypes.CDLL('./calc.so').calc
cc.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p]
def score(y):
 g=np.empty(len(X));a=np.ascontiguousarray(y,dtype=np.float64)
 cc(len(X),S.ctypes.data,a.ctypes.data,g.ctypes.data)
 return g
mult=np.bincount(H,minlength=len(H))
weights=np.sqrt(np.repeat(600./np.bincount(X.ravel(),minlength=sz),30)/mult[H])
E=sp.csr_matrix((weights,(np.arange(len(H)),H)),shape=(len(H),len(H)))
p=sp.csr_matrix((np.ones(len(H)),(np.arange(len(H)),np.arange(len(H))//6)),shape=(len(H),len(H)//6))
def form(j):
 L=mat(j)
 G=((L-(L@p)@p.T/6.)@E).tocsr()
 G.eliminate_zeros()
 return G
def update(y,g,tar,Z,reg,iters):
 J=np.flatnonzero((g<tar)|Z)
 G=form(J)
 b=tar[J]-g[J]
 diag=np.sqrt(G.power(2).sum(1).A1+.01)
 G=sp.diags(1/diag)@G
 b=b/diag
 def act(x):return G@(G.T@x)+reg*x
 x,info=cg(LinearOperator((len(J),len(J)),matvec=act),b,rtol=.002,atol=1.e-11,maxiter=iters)
 d=G.T@x
 v=d[H]*weights
 a=score(v)
 L=(g<tar)|((a<0)&(g+a<tar))|Z
 l=tar[L]-g[L];w=Z[L];z=a[L]
 def der(t):
  d=l-z*t
  return z@np.where(w,d,np.maximum(0,d))
 t1=0.;t2=1.
 if der(1)>0:t1=1.
 else:
  for _ in range(17):
   mid=(t1+t2)*.5
   if der(mid)>0:t1=mid
   else:t2=mid
 return y+t1*v,t1,info
def run(file='allsix.dat',tag='nt',dt=.002,wt=.2,n=70):
 y=pr(np.fromfile(file))
 T=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 b=(T[X]==0).any(axis=1)
 tar=np.where(b,wt,dt)
 tar[Z]=0
 start=time();step=1;info=0
 for i in range(n):
  g=score(y)
  r=tar-g
  r[~Z]=np.maximum(0,r[~Z])
  print(i,round(time()-start,1),'neg',sum(g[~Z]< -1e-8),'err %.5g low %.5g goal %.4g zero %.4g step %.4g cg %d'%(np.linalg.norm(r),min(g[~Z]),min(g[b]),max(abs(g[Z])),step,info),flush=True)
  y.tofile(tag+'.dat');g.tofile(tag+'.scores')
  if min(g[~Z])>dt*.2:
   y=pr(y)
   if min(score(y)[~Z])>dt*.1:
    print('READY',min(score(y)[~Z]),flush=True);y.tofile(tag+'.dat');break
  if i+1==n:break
  reg=.04 if i<4 else .008 if i<10 else .001 if i<20 else .0001
  y,step,info=update(y,g,tar,Z,reg,min(15+4*i,110))
if __name__=='__main__':run()
