from base import *
import pairdata as pair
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
parser.add_argument('--limitpair',type=int,default=80)
parser.add_argument('--nopaircuts',action='store_true')
args=parser.parse_args()
lo,hi,mm=args.lo,args.hi,args.mm
base=w*(.16**(lin(M(0,1))*15))*(.61**(lin(E(0,1)-M(0,1))*15))
# bias with partition sizes
same=(lin(Z(0)==Z(1))-.4)*15
base*=1.4**same
base/=base.sum()
B=list(equals(mm))
if args.fixed:
 B+=list(locally(4,True,[E(4,5)-args.fixed]))
if args.regular:
 B+=list(locally(5,True,[E(0,5)-args.fixed]))
ND=D+pair.D
def left(a):return sp.hstack((a,sp.csr_matrix((a.shape[0],pair.D))),format='csr')
def right(a):return sp.hstack((sp.csr_matrix((a.shape[0],D)),a),format='csr')
B=[left(x) for x in [sp.csr_matrix(np.ones((1,D))),*B]]
B.append(pair.marginal(5))
B.extend(right(x) for x in pair.eq(args.fixed,mm,args.regular))
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
q=pair.w.astype(float)
for V in [pair.F,pair.T]:
 q*=.31**(pair.matrix(np.zeros_like(pair.c),values=pair.mis(0,1,V)).toarray()[0]*10)
q*=.83**(pair.matrix(np.zeros_like(pair.c),values=pair.adj(0,1)).toarray()[0]*10)
base=np.r_[base,q/q.sum()]
p=np.r_[p,np.zeros(pair.D)]
b=np.eye(1,len(B))[0]
s=1/np.linalg.norm(B,axis=1)
B*=s[:,None];b*=s
u,e,v=la.svd(B,full_matrices=True)
rk=np.sum(e>1e-9)
x0=v[:rk].T@((u[:,:rk].T@b)/e[:rk])
L=v[rk:].T
note('equality rank',rk, np.linalg.norm(B@x0-b),'nvar',L.shape)
ineq=[sp.eye(ND)]+[left(a) for a in boundrows(lo,hi,mm)]+[right(a) for a in pair.inequalities(mm)]
pdata=defaultdict(list)
def psds():
 for t,n,u,a in psd(lo,hi,mm):
  if n<=args.limit:yield t,n,u,left(a)
 for t,n,u,a in pair.psd(mm):
  if n<=args.limitpair:yield t,n,u,right(a)
for t,n,u,a in psds():
 h=np.asarray(a@base).reshape(n,n)
 d=np.sqrt(np.abs(h).sum(1)+1.e-13)
 d=np.sqrt(d/d.mean())
 s=1/((d[:,None]*d[None,:]).ravel())
 A=(sp.diags(s)@a).tocsr()
 A*=n/(sp.linalg.norm(A)*1.5)
 pdata[n].append(A)
cb=[(t,n,u,left(a)) for t,n,u,a in cuts()]
def roots():
 for r in (1,2,3,4):
  for key,ids in rooted(r):
   t=E(r,r+1)
   for n,u,a in gram(r,1,ids,[t,2*mm-t]):yield n,u,a
rc=[(n,u,left(a)) for n,u,a in roots()]
if not args.nopaircuts:
 for r,key,n,u,a,b in pair.cuts(mm):
  s0=1.-2.*(u%2)
  a,b=right(a),right(b)
  rc.extend([(n,u,a),(n,u,b)])
  cb.append(('pair',n,u,sp.diags(-(s0[:,None]*s0[None,:]).ravel())@a))
rng=np.random.default_rng(1973)
def cutseed(n,u,a):
 om=u%2
 V=(u[None,:]>>np.arange(1,int(np.log2(max(u)))+1)[:,None])&1
 Y=np.vstack([np.eye(n),V,(V+om)%2,((u//2)>0)[None,:],om[None,:]])
 return ((Y[:,:,None]*(1.-Y[:,None,:])).reshape(len(Y),-1)@a)
for t,n,u,a in cb:ineq.append(sp.csr_matrix(cutseed(n,u,a)))
note("conditions",len(ineq),len(cb),list((n,len(x)) for n,x in pdata.items()))
def cutupdate(x):
 for (_,n,u,a),(_,_,at),(_,_,ar) in zip(cb,rc[::2],rc[1::2]):
  h=(at@x).reshape(n,n);j=(ar@x).reshape(n,n)
  # h=E, j=2m-E. energy = s'hs+z'jz, s in {-1,0,1}, z=1-|s|
  if h.sum()<1e-15:continue
  s0=1.-2.*(u%2)
  orig=s0@h@s0
  choices=rng.integers(-1,2,size=(128,n))
  V=(u[None,:]>>np.arange(1,int(np.log2(max(u)))+1)[:,None])&1
  y=np.vstack([(1.-2*V),s0,(1-2*V)*s0,rng.integers(2,size=(128,n))*2.-1.,choices])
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
  k=np.nonzero(val<-1.e-12)[0]
  if not len(k):continue
  U=y[k]
  U=np.unique(U*U[np.arange(len(U)),np.argmax(np.abs(U),axis=1),None],axis=0)
  Z=1.-np.abs(U)
  R=(U[:,:,None]*U[:,None,:]-s0[None,:,None]*s0[None,None,:]).reshape(len(U),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]).reshape(len(U),-1)@ar
  yield R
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
   dual=d@x0+rem[:D].min()+rem[D:].min()-rem@x0
   note(k,'norm %.3g grad %.3g mx %.3g p %.6f min %.3g gap %.3g d/f %.3g'%(np.sqrt(f),np.linalg.norm(dy),max(abs(g)),p@x,min(x),dual,dual/max(f,1e-30)))
   np.save(args.prefix,x)
   if dual>1.e-13:
    np.savez(args.prefix+'-cert',x=x,g=g,d=d,L=L,x0=x0,B=B,b=b)
    sp.save_npz(args.prefix+'-a',A)
    note('certificate',dual)
    sys.exit()
  return eps*f/2,eps*dy
 sol=so.minimize(grad,y,method='L-BFGS-B',jac=True,options={'gtol':1.e-12,'ftol':1.e-14,'maxiter':args.maxit,'maxcor':40})
 grad(sol.x,True)
 note(sol.message)
 return x0+F@sol.x
x=np.load(args.warm) if args.warm else None
for j in range(args.reps):
 x=solver(x)
 a=list(cutupdate(x))
 if not a:note('no new cuts');break
 a=np.vstack(a)
 note('cut update',len(a),min(a@x),np.linalg.norm(a@x))
 ineq.append(sp.csr_matrix(a))

