from palette import *
import argparse,sys
from scipy import linalg as la, optimize as so
from collections import defaultdict
parser=argparse.ArgumentParser()
parser.add_argument('--lo',type=float,default=.2486)
parser.add_argument('--hi',type=float,default=.3197)
parser.add_argument('--mm',type=float,default=.08)
parser.add_argument('--fixed',type=float,default=0)
parser.add_argument('--prefix',default='fg')
parser.add_argument('--maxit',type=int,default=750)
parser.add_argument('--warm',default='')
parser.add_argument('--reps',type=int,default=3)
parser.add_argument('--limit',type=int,default=60)
parser.add_argument('--strong',action='store_true')
parser.add_argument('--regular',action='store_true')
args=parser.parse_args()
lo,hi,mm=args.lo,args.hi,args.mm
base=w*(.21**(p*15))
base/=base.sum()
B=[]
if args.fixed:
 B+=list(locally(4,[E(4,5)-args.fixed]))
if args.regular:
 B+=list(locally(5,[E(0,5)-args.fixed],True))
B=sp.vstack([sp.csr_matrix(np.ones((1,D)))]+B).toarray()
b=np.eye(1,len(B))[0]
s=1/np.linalg.norm(B,axis=1)
B*=s[:,None];b*=s
u,e,v=la.svd(B,full_matrices=True)
rk=np.sum(e>1e-9)
x0=v[:rk].T@((u[:,:rk].T@b)/e[:rk])
L=v[rk:].T
note('equality rank',rk, np.linalg.norm(B@x0-b),'nvar',L.shape)
ineq=[sp.eye(D)]
labels=[('nonneg',i) for i in range(D)]
def add(rows,desc):
 A=sp.csr_matrix(rows)
 assert len(desc)==A.shape[0]
 ineq.append(A)
 labels.extend(desc)
import three
add(three.three(mm)[0][2],[('second',2)])
add(three.sharpen(mm)[0],[('fourth',i,j) for i in range(11) for j in range(10,26)])
pdata=defaultdict(list)
blocks=defaultdict(list)
def addblock(desc,n,u,a):
 h=np.asarray(a@base).reshape(n,n)
 d=np.sqrt(np.abs(h).sum(1));d=np.sqrt(d/d.mean())
 s=1/((d[:,None]*d[None,:]).ravel())
 A=(sp.diags(s)@a).tocsr()
 f=n/(sp.linalg.norm(A)*1.5)
 A*=f
 pdata[n].append(A)
 blocks[n].append((desc,u,(np.sqrt(f)/d).tolist()))
for r in (0,2,4):
 for key,ids in rooted(r):
  for n,u,a in gram(r,(N-r)//2,ids):addblock(('core',r,key),n,u,a)
  if r<=2:
   wts=[hi-E(4,5)]+[E(4,5)*((Z(4)!=k)&(Z(5)!=k))-mm for k in range(3)]
   for lab,(n,u,a) in enumerate(gram(r,(N-r)//2-1,ids,wts)):
    addblock(('local',r,key,lab),n,u,a)
r=1
for key,ids in rooted(r):
 wts=[.5-E(0,5),E(0,5)-2*mm,.5-(Z(5)==0)]
 for label,(n,u,a) in enumerate(gram(1,2,ids,wts)):
  addblock(('extra',1,key,label),n,u,a)
cb=[]
for r in range(1,5):
 for key,ids in rooted(r):
  t=E(r,r+1)
  (_,_,a),(n,u,b0)=gram(r,1,ids,[t,2*mm-t])
  cb.append((r,key,n,u,a,b0))
rng=np.random.default_rng(1973)
added=set()
def seeds(n,u):
 C=np.where((u%3)[None,:]==np.arange(3)[:,None],1.,-1.)
 if max(u)<3:return C
 V=1.-2.*((u[None,:]//3)>>np.arange(int(np.log2(max(u)//3))+1)[:,None]&1)
 return np.vstack([C,V,(V[:,None,:]*C[None,:,:]).reshape(-1,n)])
def cutupdate(x,ternary=False):
 best=1;number=0
 for r,key,n,u,at,ar in cb:
  h=(at@x).reshape(n,n);j=(ar@x).reshape(n,n)
  if h.sum()<1.e-15:continue
  orig=j.sum()
  choices=rng.integers(-1,2,size=(192 if ternary else 0,n))
  y=np.vstack([seeds(n,u),rng.integers(2,size=(192,n))*2.-1.,choices])
  z=1.-np.abs(y)
  mid=len(y)-len(choices)
  for _ in range(12):
   change=False
   for i in rng.permutation(n):
    f=y@h[i]-h[i,i]*y[:,i]
    g=2*(z@j[i])+j[i,i]*(1-2*z[:,i])-h[i,i]
    yn=np.where(f>0,-1.,1.)
    use=np.abs(f)<1e-14
    yn[use&(y[:,i]!=0)]=y[use&(y[:,i]!=0),i]
    yn[mid:][g[mid:]<-2*np.abs(f[mid:])-1e-14]=0
    if np.any(yn!=y[:,i]):change=True
    y[:,i]=yn;z[:,i]=1.-np.abs(yn)
   if not change:break
  val=(y*(y@h)+z*(z@j)).sum(1)-orig
  k=np.nonzero(val<-1.e-13)[0]
  if not len(k):continue
  U=y[k]
  U=np.unique(U*U[np.arange(len(U)),np.argmax(np.abs(U),axis=1),None],axis=0)
  Z=1.-np.abs(U)
  R=(U[:,:,None]*U[:,None,:]).reshape(len(U),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]-1.).reshape(len(U),-1)@ar
  keep=[]
  for row in R:
   b=row.round(13).tobytes()
   keep.append(b not in added)
   added.add(b)
  if not any(keep):continue
  best=min(best,min(R[keep]@x));number+=sum(keep)
  add(R[keep],[('cut',r,key,u,a0.astype(int)) for a0 in U[keep]])
 note('cutupdate',number,best)
 return number


import pickle
for item in pickle.load(open('source-mat','rb'))[0][-30:]:
 t,r,key,u,U=item
 if np.any(U==0) and not args.strong:continue
 idx=next(i for i,blk in enumerate(cb) if blk[0:2]==(r,key))
 _,_,n,u0,at,ar=cb[idx]
 assert (u0==u).all()
 Z=1.-np.abs(U)
 row=np.outer(U,U).ravel()@at+(np.outer(Z,Z)-1.).ravel()@ar
 add(row,[item])
P=sp.vstack(sum(pdata.values(),[]),format='csr')
def solver(warm=None):
 H=sp.vstack(ineq,format='csr')
 hz=np.sqrt(np.asarray(H.multiply(H).sum(1)).ravel())
 H=H[hz>1e-12]
 hz=hz[hz>1e-12]
 H=sp.diags(1/hz)@H
 A=sp.vstack([H,P],format='csr')
 note('system',A.shape,A.nnz)
 # precondition with row metric
 AT=A.T
 K=(AT@A).toarray()
 U=la.cholesky(L.T@K@L+1.e-4*np.eye(L.shape[1]))
 F=la.solve_triangular(U.T,L.T,lower=True).T
 if warm is None:warm=base
 y=U@(L.T@(warm-x0))
 eps=1.e8
 k=0
 def grad(y,final=False):
  nonlocal k
  k+=1
  x=x0+F@y
  z=A@x
  g=np.empty_like(z)
  q=H.shape[0]
  g[:q]=np.minimum(z[:q],0.)
  for n,mats in pdata.items():
   r=q+len(mats)*n*n
   vals,V=np.linalg.eigh(z[q:r].reshape(-1,n,n))
   g[q:r]=((V*np.minimum(vals,0.)[:,None,:])@V.swapaxes(1,2)).ravel()
   q=r
  d=AT@g
  f=g@g
  # g is in negative cone; -g feasible dual; dot x with A'g positive => impossible
  dy=F.T@d
  if k in (1,20,50) or k%100==0 or final:
   rem=L@(L.T@d)
   dual=d@x0+rem.min()-rem@x0
   note(k,'norm %.3g grad %.3g mx %.3g p %.6f min %.3g gap %.3g d/f %.3g'%(np.sqrt(f),np.linalg.norm(dy),max(abs(g)),p@x,min(x),dual,dual/max(f,1e-30)))
   np.save(args.prefix,x)
   if dual>1.e-20 and (np.abs(d).max()<50*dual or dual>1.e-11):
    np.savez(args.prefix+'-cert',x=x,g=g,d=d,L=L,x0=x0,B=B,b=b)
    sp.save_npz(args.prefix+'-a',A)
    import pickle
    with open(args.prefix+'-mat','wb') as out:pickle.dump((labels,blocks,H.shape[0],hz),out)
    assert H.shape[0]==len(labels)
    note('certificate',dual)
    sys.exit()
  return eps*f/2,eps*dy
 sol=so.minimize(grad,y,method='L-BFGS-B',jac=True,options={'gtol':1.e-12,'ftol':1.e-14,'maxiter':args.maxit,'maxcor':40})
 def newton(y,rounds=45):
  reg=1.e-6
  def hess(y):
   z=A@(x0+F@y)
   q=H.shape[0]
   z0=H[z[:q]<0].toarray()
   M=z0.T@z0
   for n,mats in pdata.items():
    r=q+len(mats)*n*n
    vals,V=np.linalg.eigh(z[q:r].reshape(-1,n,n))
    for a0,d0,V0 in zip(mats,vals,V):
     neg=np.nonzero(d0<0)[0]
     if len(neg)==0:continue
     coef=np.ones((len(neg),n))
     rest=np.nonzero(d0>=0)[0]
     coef[:,rest]=-2*d0[neg,None]/(d0[None,rest]-d0[neg,None])
     # n x (n*D) sparse
     A0=a0.reshape((n,n*D))
     Z=(V0[:,neg].T@A0).reshape(len(neg),n,D)
     Y=(V0.T@Z*np.sqrt(coef)[:,:,None]).reshape(-1,D)
     M+=Y.T@Y
    q=r
   return F.T@M@F
  for itx in range(rounds):
   f,g=grad(y,itx%5==0)
   f/=eps;g/=eps
   if f<1.e-27:break
   M=hess(y)
   for rs in range(12):
    d=la.solve(M+reg*np.eye(len(y)),-g,assume_a='pos')
    old=-g@d-.5*d@M@d
    fnew=grad(y+d)[0]/eps
    if fnew<f-.02*old:break
    reg*=6
   if itx%5==0:note('newton',itx,'%.3g'%reg,'%.3g'%((f-fnew)/max(old,1.e-40)))
   if fnew>=f:break
   y=y+d
   if fnew<f-.75*old:reg=max(1.e-16,reg/6)
  return y
 y=sol.x
 if sol.fun>eps*1.e-27 :y=newton(y)
 grad(y,True)
 return x0+F@y

x=np.load(args.warm) if args.warm else None
if x is not None:cutupdate(x,args.strong)
for j in range(args.reps):
 x=solver(x)
 if not cutupdate(x,args.strong):break
