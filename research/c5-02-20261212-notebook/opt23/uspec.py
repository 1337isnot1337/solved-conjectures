from plainfast import *
import plcache as pl,lpl
import scipy.linalg as la
import scipy.optimize as so
from collections import defaultdict
import argparse,sys
parser=argparse.ArgumentParser()
parser.add_argument('--fixed',type=float,default=0)
parser.add_argument('--lo',type=float,default=.2486)
parser.add_argument('--hi',type=float,default=.3197)
parser.add_argument('--mm',type=float,default=.08)
parser.add_argument('--floor',action='store_true')
parser.add_argument('--cap',type=float,default=0.)
parser.add_argument('--maxit',type=int,default=200)
parser.add_argument('--reps',type=int,default=5)
parser.add_argument('--warm',default='tw29.npy')
parser.add_argument('--prefix',default='ut')
parser.add_argument('--limit',type=int,default=150)
parser.add_argument('--plain',action='store_true')
args=parser.parse_args()
P=args.fixed;cap=args.cap
def matrices():
 for t,n,u,a in pl.get('core'):
  if n<=args.limit:yield ('core',*t[1:]),n,a
 for tag,*data in lpl.data():
  if tag!='op':continue
  r,n,f,A,J=data
  if cap and n<=args.limit and r<=2:yield ('spec',r),n,(f@(E7-cap*B7))+A
 for r,key,n,u,a,es in pl.get('p'):
  if n>args.limit:continue
  for e in es:
   yield ('lo',r,key),n,e-args.lo*a
   yield ('hi',r,key),n,args.hi*a-e
 if args.floor:
  for r,key,n,u,a,es in pl.get('deg'):
   if n>args.limit:continue
   for i,e in enumerate(es):
    yield ('min',r,key,i),n,e-2*args.mm*a
    yield ('max',r,key,i),n,.5*a-e
(B6,E6),(B7,E7)=pl.get('local')
B=sp.vstack([sp.csr_matrix(np.ones((1,D)))]+([E7-P*B7] if P else [])).toarray()
e=np.linalg.norm(B,axis=1)
B=B/e[:,None]
b=np.zeros(len(B));b[0]=1/e[0]
u,d,v=la.svd(B,full_matrices=True)
k=np.sum(d>1.e-10)
x0=v[:k].T@((u[:,:k].T@b)/d[:k])
F=v[k:].T
note('equality',D,k,np.linalg.norm(B@x0-b))
base=w*.44**(p*28);base/=base.sum()
data=defaultdict(list)
for t,n,a in matrices():
 w=np.sqrt((np.abs(a)@base).reshape(n,n).sum(1)+1e-12)
 w=np.sqrt(w/w.mean())
 s=1./np.outer(w,w).ravel()
 a=sp.diags(s)@a
 data[n].append((a*n/sp.linalg.norm(a),t))
A=sp.vstack([a for g in data.values() for a,t in g],format='csr')
note('A',A.shape,A.nnz)
G=F.T@(A.T@(A@F))+np.eye(F.shape[1])
extra=[E6-args.lo*B6,args.hi*B6-E6]
if args.floor:extra.extend([E7-2*args.mm*B7,.5*B7-E7])
for i,t in enumerate(extra):extra[i]=sp.diags(1/np.linalg.norm(t.toarray(),axis=1))@t
obj=0.
def call(warm):
 H=sp.vstack([sp.eye(D),*extra],format='csr')
 HF=H[D:]@F
 U=la.cholesky(G+HF.T@HF)
 Y=la.solve_triangular(U.T,F.T,lower=True).T
 V=sp.vstack([H,A],format='csr')
 VT=V.T
 counter=0
 def fun(y,last=False):
  nonlocal counter
  counter+=1
  x=x0+Y@y
  z=V@x;r=np.empty_like(z)
  k=H.shape[0]
  r[:k]=np.minimum(z[:k],0.)
  for n,g in data.items():
   t=k+n*n*len(g)
   d,u=np.linalg.eigh(z[k:t].reshape(-1,n,n))
   r[k:t]=((u*np.minimum(d,0.)[:,None,:])@u.swapaxes(1,2)).ravel()
   k=t
  d=VT@r
  g=Y.T@d
  f=r@r
  if counter in (1,25) or counter%100==0 or last:
   rem=F@(F.T@d)
   cert=d@x0+rem.min()-rem@x0
   note(counter,'norm %.3g grad %.3g min %.3g gap %.3g rel %.3g'%(np.sqrt(f),np.linalg.norm(g),min(x),cert,cert/max(f,1.e-29)))
   np.save(args.prefix,x)
   if cert>1.e-12:
    np.savez(args.prefix+'-cert',x=x,g=r,d=d)
    note('found',cert)
    sys.exit()
  return (f*.5e10,g*1e10)
 res=so.minimize(fun,U@(F.T@(warm-x0)),method='L-BFGS-B',jac=True,options={'maxiter':args.maxit,'ftol':2e-15,'gtol':1e-12,'maxcor':32})
 fun(res.x,True)
 return x0+Y@res.x
rng=np.random.default_rng(8564)
cuts=pl.get('cuts')
def newcuts(x):
 for r,key,n,u,at,ar in cuts:
  if r>5 and args.plain:continue
  a=(at@x).reshape(n,n)
  # unassigned mass correction, 8/47
  ar=(args.mm/.08)*(ar+at)-at
  j=((8/47/.16)*(ar+at)-at)@x
  j=j.reshape(n,n)
  j0=(ar@x).sum()
  if j0>=0 and j0<1.e-14:continue
  # entries plainfast.cb loaded below
  t=np.arange(max(1,int(max(u)).bit_length()))
  S=1.-2*((u[:,None]>>t)&1).T
  y=np.vstack([S,rng.integers(2,size=(80,n))*2.-1.,rng.integers(-1,2,size=(80,n))])
  z=1.-np.abs(y)
  for _ in range(12):
   changed=False
   for i in rng.permutation(n):
    f=y@a[i]-a[i,i]*y[:,i]
    b=2*(z@j[i])+j[i,i]*(1-2*z[:,i])-a[i,i]
    yn=np.where(f>0.,-1.,1.)
    use=np.abs(f)<1.e-15
    yn[use&(y[:,i]!=0)]=y[use&(y[:,i]!=0),i]
    yn[-80:][b[-80:]<-2*np.abs(f[-80:])-1e-15]=0.
    if np.any(yn!=y[:,i]):changed=True
    y[:,i]=yn;z[:,i]=1.-np.abs(yn)
   if not changed:break
  v=(y*(y@a)+z*(z@j)).sum(1)-j0
  if min(v)>=-1.e-11:continue
  Y=y[v<-1.e-11]
  Y=np.unique(Y*Y[np.arange(len(Y)),np.argmax(np.abs(Y),axis=1),None],axis=0)
  Z=1.-np.abs(Y)
  R=(Y[:,:,None]*Y[:,None,:]).reshape(len(Y),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]).reshape(len(Y),-1)@((8/47/.16)*(ar+at)-at)
  R-=ar.sum(axis=0).A
  for a in R:
   yield a
warm=np.load(args.warm)[-D:] if args.warm else base
def add(x):
 h=list(newcuts(x))
 if not h:return False
 h=np.stack(h)
 h=h/np.maximum(np.linalg.norm(h@F,axis=1),.0001)[:,None]
 note('cuts',len(h),np.min(h@x))
 extra.append(sp.csr_matrix(h))
 return True
for f in os.getenv('PRE','ut285c.npy,tw29.npy,ub26.npy,ut29.npy,sc305.npy').split(','):
 if f:add(np.load(f)[-D:])
for j in range(args.reps):
 x=call(warm);warm=x; note("p",p@x)
 if not add(x):note("no cuts");break
