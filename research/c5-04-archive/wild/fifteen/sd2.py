from setup import *
import scipy.linalg as la
import clarabel as cb
from g import grams
def normgram(z):
 s,W,b=z['s'],z['W'],z['b']
 path=Path('psds.pkl')
 if path.exists():return pickle.load(path.open('rb'))
 c=np.array([.23077**A[i]*.104895**B[i]for i in s])
 Y=np.column_stack((b,W))
 out=[]
 for sh,n,G in grams():
  g=G[:,s]
  v0=(g@c).reshape(n,n)
  base=np.abs(np.diag(v0))
  w=1/np.sqrt(np.maximum(base,1e-12*base.max(initial=1)))
  L=(g@Y).reshape(n,n,-1)*w[:,None,None]*w[None,:,None]
  F=L.reshape(n,-1)
  v,U=la.eigh(F@F.T)
  ix=v>max(1e-15,1e-11*v.max(initial=0.))
  m=ix.sum()
  if not m:continue
  t=U[:,ix]/(v[ix]**.25)
  R=np.einsum('ia,ijk,jb->abk',t,L,t,optimize=True)
  a,h=np.tril_indices(m)
  V=R[a,h,:]*np.where(a==h,1.,np.sqrt(2.))[:,None]
  V[abs(V)<1e-10]=0.
  out.append((sh,int(m),V))
 print('blocks',len(out),sum(m*(m+1)//2 for sh,m,V in out),[(sh,m)for sh,m,V in out if m>5],time.process_time(),flush=True)
 pickle.dump(out,path.open("wb"))
 return out
def solve(mode=1,ine=0,verb=0):
 eq,ie,cls,n,sel=setup(True,2,ine)
 z=np.load('red.npz');s,W,b=z['s'],z['W'],z['b']
 k=W.shape[1];m=k+len(cls)
 # optimized success linear, constraints Gx+b >=0 in cones
 h=[];r=[];cones=[]
 def add(H,c,cone):
  h.append(sp.csc_matrix(H));r.append(c);cones.append(cone)
 def linear(rows,ist):
  A,v=mat(rows,n)
  H=sp.hstack([A[:,s]@W,A[:,N:]],format='csr')
  c=A[:,s]@b-v
  d=1/np.maximum(np.abs(c)+np.sqrt(np.array(H.multiply(H).sum(axis=1))[:,0]),1e-11)
  add(-sp.diags(d)@H,-d*c,ist(len(rows)))
 linear([(row,t)for row,t in eq if max(row)>=N],cb.ZeroConeT)
 from p15 import rows,types
 ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
 tar=np.linalg.inv(ys)
 marg=[({0:-r[0],15:-r[1],14:-r[2]},0.)for r in tar.T]
 linear(marg,cb.NonnegativeConeT)
 linear(ie+[({i:-1},0)for i in sel],cb.NonnegativeConeT)
 if mode:
  for sh,m1,F in normgram(z):
   if mode<len(sh):continue
   add(sp.hstack((sp.csc_matrix(F[:,1:]),sp.csc_matrix((len(F),len(cls))))),F[:,0],cb.PSDTriangleConeT(m1))
 c=np.zeros(m);c[k]=1.
 H=sp.vstack(h,format='csc');v=np.concatenate(r)
 print('program',m,H.shape,H.nnz,time.process_time(),flush=True)
 cfg=cb.DefaultSettings();cfg.max_threads=1;cfg.verbose=bool(verb);cfg.max_iter=80
 cfg.tol_gap_abs=cfg.tol_gap_rel=cfg.tol_feas=1e-7
 solver=cb.DefaultSolver(sp.csc_matrix((m,m)),c,-H,v,cones,cfg)
 sol=solver.solve()
 print(sol.status,sol.obj_val,sol.r_prim,sol.r_dual,time.process_time())
 if sol.x is not None:
  X=np.array(sol.x)
  x=np.zeros(n);x[s]=W@X[:k]+b;x[N:]=X[k:]
  display(x,cls)
  np.save('y%s_%s.npy'%(mode,ine),x)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
