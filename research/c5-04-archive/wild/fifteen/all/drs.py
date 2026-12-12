from setup import *
from p15 import rows,types
import scipy.linalg as la
def make(non=0,fac=1.,pin=True):
 eq,ie,cls,n,sel=setup(True,4,0)
 ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
 ie+=[({0:-r[0],15:-r[1],14:-r[2]},0.)for r in np.linalg.inv(ys).T]
 base=sp.load_npz('basis4.npz');R=sp.load_npz('eq4.npz')
 m=base.shape[1];k=len(cls)
 sc=np.array([.23**a*.105**b for a,b in zip(A,B)])
 axis=1/np.maximum(sc,1e-8)
 L=sp.block_diag((base,sp.eye(k)*.003),format='csc')
 Aeq,d=mat([(u,v)for u,v in eq if max(u)>=N or v]+([({N:1.},0)]if pin else []),n)
 LHS=sp.vstack([sp.hstack([R,sp.csr_matrix((R.shape[0],k))]),Aeq@L],format="csr")
 d=np.r_[np.zeros(R.shape[0]),d]
 scales=1/np.sqrt(LHS.multiply(LHS).sum(axis=1)).A1
 Q,T=la.qr((sp.diags(scales)@LHS).toarray().T)
 x0=Q[:,:len(d)]@la.solve_triangular(T[:len(d)].T,d*scales,lower=True)
 null=Q[:,len(d):]
 print("eq",LHS.shape,min(abs(np.diag(T))),"res",max(abs(LHS@x0-d)),time.process_time(),flush=True)
 blocks=pickle.load(open('blocks.pkl','rb'))
 G=sp.vstack([h for sh,r,h in blocks])
 J=[sp.hstack([G,sp.csr_matrix((G.shape[0],k))]),-(mat(ie,n)[0]@L),fac*sp.hstack([sp.csr_matrix((k,m)),sp.eye(k)])]
 if non:
  J.append(sp.hstack([sp.diags(axis)@base*non,sp.csr_matrix((N,k))]))
 M=sp.vstack(J,format="csr")
 Z=M@null
 print("gram",M.shape,M.nnz,time.process_time(),flush=True)
 U,H=la.qr(Z,mode="economic",overwrite_a=True,check_finite=False)
 Y=M@x0
 anchor=Y-U@(U.T@Y)
 print("qr",np.min(abs(np.diag(H))),np.max(abs(np.diag(H))),np.linalg.norm(anchor),time.process_time(),flush=True)
 def back(y):
  x=x0+null@la.solve_triangular(H,U.T@(y-Y))
  return L@x
 return [(sh,r)for sh,r,h in blocks],k,U,anchor,back
def solve(it,non=0.,fac=1.):
 blocks,k,U,anchor,back=make(non,fac)
 info=[]
 p=0
 for sh,r in blocks:
  a,b=np.tril_indices(r)
  v=np.where(a==b,1.,np.sqrt(2.))
  sl=slice(p,p+len(a))
  info.append((a,b,v,sl,np.empty((r,r))))
  p+=len(a)
 def cone(x):
  y=np.maximum(x,0.)
  for a,b,v,sl,G in info:
   G[a,b]=x[sl]/v
   e,Q=np.linalg.eigh(G)
   if e[0]>0:y[sl]=x[sl];continue
   if e[-1]<=0:y[sl]=0.;continue
   Y=(Q*np.maximum(0.,e))@Q.T
   y[sl]=Y[a,b]*v
  return y
 y=anchor.copy()
 z=y.copy()
 for i in range(1,it+1):
  w=cone(y)
  t=2*w-y
  x=anchor+U@(U.T@t)
  dy=x-w
  y+=1.6*dy
  if i in (1,10,30,75,150) or i%250==0:
   v=back(x)
   gap=np.linalg.norm(x-cone(x))
   print(i,'gap',round(gap,8),'dual',round(anchor@(y-w),8),'rel',round(gap/np.linalg.norm(x),8),'norm',round(np.linalg.norm(y),6),'minP',round(v[:N].min(),8),'minG',round(v[N:].min(),8),'cpu',round(time.process_time(),1),flush=True)
   np.save('candidate%s.npy'%non,v)
   if gap<1.e-8:break
if __name__=='__main__':solve(int(sys.argv[1]),*map(float,sys.argv[2:]))
