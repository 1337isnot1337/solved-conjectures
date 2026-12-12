from markedmom import *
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
parser.add_argument('--limitpair',type=int,default=160)
parser.add_argument('--nodesc',action='store_true')
parser.add_argument('--nodegree',action='store_true')
parser.add_argument('--primary',action='store_true')
parser.add_argument('--nopaircuts',action='store_true')
parser.add_argument('--amin',type=float,default=.429)
parser.add_argument('--amax',type=float,default=.50)
parser.add_argument('--afix',type=float,default=0)
parser.add_argument('--nostat',action='store_true')
args=parser.parse_args()
lo,hi,mm=args.lo,args.hi,args.mm
base=w*.50**(p*N*(N-1)/2)*2.4**(alpha*N)*.25**(mono*N*(N-1)/2)
base/=base.sum()
(Q5,D5,A5,F5,I5,Z5),(Q4,P4,T4,A4),(q4,f4,a4),(q5,d5,a5,f5,i5,z5)=get('local')
B=[sp.csr_matrix(np.ones((1,D))), f4+2*mm*a4-mm*q4]
ineq=[sp.eye(D)]
if args.regular:B.append(D5-args.fixed*Q5)
else:ineq.extend((D5-2*mm*Q5,A5-D5))
if args.fixed:B.append(P4-args.fixed*Q4)
else:ineq.extend((P4-lo*Q4,hi*Q4-P4))
if args.afix:B.append(A5-args.afix*Q5)
else:ineq.extend((A5-args.amin*Q5,args.amax*Q5-A5))
ineq.extend((D5-2*F5,T4-mm*Q4,mm*(q5-z5)-f5,f5+i5-mm*(q5-z5)))
ineq.extend(moments(mm))
scalar=[('trivial',j) for j in range(D)]
def classes(r,dist,hide):
 h=hcode(r,hide)
 q=np.unique(h)
 return list(map(int,np.unique(rt(r,q,dist,hide))))
def coords(z):
 r=4 if z in ['min','max','al','ah','mono','sl','sh'] else 3 if z!='fourth' else 1
 h=z in ['sl','sh','stat','square','other','fourth']
 d=r==4 or z in ['square','other','fourth']
 return [(z,k) for k in classes(r,d,h)]
tags=['min','max','low','high','al','ah','mono','side','sl','sh','square','other']
for t,Z0 in zip(tags,ineq[1:]):
 L0=coords(t)
 assert len(L0)==Z0.shape[0]
 scalar.extend(L0)
for k0 in range(1,25):scalar.extend([(tag,i,k0) for tag,i in coords('fourth')])
assert len(scalar)==sum(a.shape[0] for a in ineq)
equal=coords('stat')
rawB=B[1].copy()
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
b=np.eye(1,len(B))[0]
s=1/np.linalg.norm(B,axis=1)
B*=s[:,None];b*=s
u,e,v=la.svd(B,full_matrices=True)
rk=np.sum(e>1e-9)
x0=v[:rk].T@((u[:,:rk].T@b)/e[:rk])
L=v[rk:].T
note('equality rank',rk, np.linalg.norm(B@x0-b),'nvar',L.shape)
pdata=defaultdict(list)
blocks=defaultdict(list)
def psds():
 for r,key,n,u,a in get('core'):
  if n<=args.limitpair:yield ('core',r,key),n,u,a
 if not args.nodegree:
  for r,key,n,u,a,es in get('degree'):
   if n>args.limitpair:continue
   e=es[0]
   if not args.afix:
    yield ('al',r,key),n,u,e-args.amin*a
    yield ('ah',r,key),n,u,args.amax*a-e
   for j in range(r):
    t,f=es[1+2*j:3+2*j]
    if not args.regular:
     yield ('min',r,key,j),n,u,t-2*mm*a
     yield ('max',r,key,j),n,u,e-t
    yield ('mono',r,key,j),n,u,t-2*f
 if not args.nodesc:
  for r,key,n,u,a,es in get('p'):
   if not args.fixed:
    yield ('low',r,key),n,u,es[0]-lo*a
    yield ('high',r,key),n,u,hi*a-es[0]
   yield ('side',r,key),n,u,es[1]-mm*a
 if not args.nostat:
  for r,key,n,u,(a,f,h) in get('station'):
   yield ('sl',r,key),n,u,mm*a-f
   yield ('sh',r,key),n,u,f+h-mm*a
for t,n,u,a in psds():
 h=np.asarray(a@base).reshape(n,n)
 d=np.sqrt(np.abs(h).sum(1)+1.e-13)
 d=np.sqrt(d/d.mean())
 s=1/((d[:,None]*d[None,:]).ravel())
 A=(sp.diags(s)@a).tocsr()
 if not A.nnz:continue
 f0=n/(sp.linalg.norm(A)*1.5)
 blocks[n].append((t,u,np.sqrt(f0)/d,a))
 A*=f0
 pdata[n].append(A)
rng=np.random.default_rng(1973)
unsigned=[]
for r,key,n,u,a,b in get('cuts'):
 ar=2*mm*b-a
 unsigned.append((r,key,n,u,a,ar))
 if r<=2:
  Y=(np.arange(8)[:,None]>>(u%4)[None,:])&1
  T=1.-2.*Y
  A=(T[:,:,None]*T[:,None,:]).reshape(len(Y),-1)@a-np.asarray(ar.sum(axis=0))
  scalar.extend([("cut",r,key,u,y) for y in T])
  ineq.append(sp.csr_matrix(A))
def combined():
 for r,key,n,u,at,ar in unsigned:yield n,u,at,ar,False
seen=set()
def cutupdate(x):
 for r,key,n,u,at,ar in unsigned:
  signed=False
  h=(at@x).reshape(n,n);j=(ar@x).reshape(n,n)
  if h.sum()<1.e-14:continue
  s0=1.-2.*(u%2)
  orig=s0@h@s0 if signed else j.sum()
  choices=rng.integers(-1,2,size=(96,n))
  V=(u[None,:]>>np.arange(0,int(np.log2(max(1,max(u))))+1)[:,None])&1
  C=1.-2.*((np.arange(8)[:,None]>>(u%4)[None,:])&1)
  y=np.vstack([C,(1.-2*V),s0,(1-2*V)*s0,rng.integers(2,size=(96,n))*2.-1.,choices])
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
  R=(U[:,:,None]*U[:,None,:]-(s0[None,:,None]*s0[None,None,:] if signed else 0)).reshape(len(U),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]-(0 if signed else 1.)).reshape(len(U),-1)@ar
  if len(R)>20:
   m0=np.argsort(R@x)[:20];R=R[m0];U=U[m0]
  for row,y0 in zip(R,U):
   b0=row.round(13).tobytes()
   if b0 in seen:continue
   seen.add(b0)
   scalar.append(("cut",r,key,u,y0))
   yield row
P=sp.vstack(sum(pdata.values(),[]),format='csr')
note('psd',P.shape,P.nnz,len(unsigned))
def solver(warm=None):
 H=sp.vstack(ineq,format='csr')
 hz=np.sqrt(np.asarray(H.multiply(H).sum(1)).ravel())
 keep=np.nonzero(hz>1e-12)[0]
 assert len(scalar)==H.shape[0]
 rawH=H[keep]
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
   if final:note('weights',alpha@x,p@x,mono@x)
   np.save(args.prefix,x)
   if dual>1.e-14:
    import pickle
    with open(args.prefix+'-raw','wb') as txt:
     pickle.dump((args,rawH,rawB,[scalar[j] for j in keep],equal,[(n,blocks[n]) for n in blocks],z,g,hz,x),txt,protocol=5)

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
 if sol.fun>eps*1.e-27 and j>0 and args.strong:y=newton(y)
 grad(y,True)
 return x0+F@y

x=np.load(args.warm) if args.warm else None
if x is not None:
 a=list(cutupdate(x))
 if a:ineq.append(sp.csr_matrix(np.vstack(a)))
for j in range(args.reps):
 x=solver(x)
 a=list(cutupdate(x))
 if not a:note('no new cuts');break
 a=np.vstack(a)
 note('cut update',len(a),min(a@x),np.linalg.norm(a@x))
 ineq.append(sp.csr_matrix(a))

