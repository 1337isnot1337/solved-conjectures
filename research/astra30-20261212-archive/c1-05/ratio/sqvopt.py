from sqa import *
V=np.load('v0.npy')
grp=Group()
s=slopes([0,.5,.7,.82,.91,.97,1.])
def calc(X,case=0):
 g=Group(case)
 n=len(X)
 H=X[:,:9]
 Z=np.einsum('ijk,lk->lij',g.Z[:,:,:9],H)
 T=H@g.theta[:,:9].T
 local=g.pair[1]!=None and case!=0
 A=np.zeros((n,9));B=np.zeros_like(A)
 for i,U in zip(g.pair,[A,B]):
  if i is not None:U[:,:6]=np.einsum('li,lij->lj',X[:,:len(g.E)+1]@g.rs[i,:,:len(g.E)+1].T,Z)
  U[:,6:]=-t*T
 out=[]
 if g.g==None:
  out+=[A]
 elif case==0:
  C=np.zeros_like(A)
  C[:,6:]=np.minimum(.5*X[:,5],.2929)[:,None]*T
  out+=[u*A+v*B+C for u,v in s]
 else:
  p=X[:,g.E.index(tuple(g.pair))+1]
  val=np.where(p<.5,(1-g.g)/2,p-g.g*np.maximum(p,2*p-c0))
  C=np.zeros_like(A);C[:,6:]=val[:,None]*T
  out+=[u*A+v*B+C for u,v in s]
 if case==0:
  out+=[A,-np.c_[Z[:,0],np.zeros_like(T)],-np.c_[np.zeros_like(Z[:,0]),T]]
 wnorm=np.c_[Z.sum(axis=1),T]
 return np.array(out),wnorm
def setup(X):
 g=grp
 return np.einsum('ijk,lk->lij',g.Z[:,:,:9],X),X@g.theta[:,:9].T
def point_options(X):
 Z,T=setup(X)
 return np.c_[Z.sum(axis=1),T]
def find(X=V,extra=None,rounds=100):
 C,W=calc(X)
 if extra is not None:C=np.vstack([C.reshape(-1,9),extra])
 C=C.reshape(-1,9)
 h=hpbuild([np.r_[W.mean(axis=0),0],np.r_[-W.mean(axis=0),0],np.r_[np.zeros(9),1]],[1.,-1.,1.],10)
 for i in range(9):h.changeColBounds(i,-3.,3.)
 for k in range(rounds):
  obj,sol,d=optimize(h,np.r_[np.zeros(9),-1.])
  if sol is None:raise Exception("Infeasible")
  w=sol[:9]
  A=C@w-obj
  if np.max(A)<1e-8:break
  for idx in np.argsort(-A)[:12]:
   if A[idx]>1e-8:h.addRow(-hp.kHighsInf,0,10,np.arange(10),np.r_[C[idx],1.])
 return np.array(w),obj,k
if __name__=='__main__':
 for filt in [V[:,5:].sum(axis=1)<=4.01,V[:,5:].sum(axis=1)<3.98,V[:,5:].sum(axis=1)<3.65,V[:,5:].min(axis=1)<.75,V[:,5:].min(axis=1)>.65]:
  print(sum(filt),find(V[filt]),flush=True)
