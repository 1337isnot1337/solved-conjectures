from base import *
import plcache as pl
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

import lamarg as laa,lamsep
DY=laa.DY
QGW=float(os.getenv('QGW',str(laa.GW(args.fixed))))
LM=float(os.getenv('LM','.60'))
note("Q,LM",QGW,LM)
U=D+pl.D
import lpl
DU=lpl.UD
ND=U+DY+DU
lpd=lpl.data()
def fourth(a):return sp.hstack((sp.csr_matrix((a.shape[0],U)),a,sp.csr_matrix((a.shape[0],DY))),format='csr')
def fourth2(a):return right(a@lpl.proj)-fourth(a)
def left(a):return sp.hstack((a,sp.csr_matrix((a.shape[0],ND-D))),format='csr')
def right(a):return sp.hstack((sp.csr_matrix((a.shape[0],D)),a,sp.csr_matrix((a.shape[0],DY+DU))),format='csr')
def third(a):return sp.hstack((sp.csr_matrix((a.shape[0],U+DU)),a),format='csr')
def remain(a):return left(a@laa.proj)-third(a)
B=[left(x) for x in [sp.csr_matrix(np.ones((1,D))),*B]]
(sn,pn),=pl.get('link')
B.append(left(sn)-right(pn))
(B6,E6),(B7,E7)=pl.get('local')
if args.fixed:B.append(right(E6-args.fixed*B6))
if args.regular:B.append(right(E7-args.fixed*B7))
eq0,*eq1=laa.eq(args.fixed,mm,args.regular)
lcap=QGW*B[0]-third(eq0)
B.extend([third(a) for a in eq1])
for tag,*data in lpd:
 if tag=='eq':
  a,bb=data;B.append(fourth(a)-third(bb))
 if tag=='degree' and args.regular:
  a,bb=data;B.append(fourth(bb-args.fixed*a))
B=sp.vstack(B).toarray()
B=B[np.linalg.norm(B,axis=1)>1.e-12]
q=pl.w.astype(float)*.38**(pl.p*28)
base=np.r_[base,q/q.sum(),QGW*(lpl.proj@(q/q.sum())),QGW*(laa.proj@base)]
p=np.r_[p,np.zeros(ND-D)]
b=np.eye(1,len(B))[0]
s=1/np.linalg.norm(B,axis=1)
B*=s[:,None];b*=s
u,e,v=la.svd(B,full_matrices=True)
rk=np.sum(e>1e-9)
x0=v[:rk].T@((u[:,:rk].T@b)/e[:rk])
L=v[rk:].T
note('equality rank',rk, np.linalg.norm(B@x0-b),'nvar',L.shape)
ineq=[sp.eye(ND)]+[left(a) for a in boundrows(lo,hi,mm)]
if not args.fixed:ineq.extend((right(E6-lo*B6),right(hi*B6-E6)))
if not args.regular:ineq.extend((right(E7-2*mm*B7),right(.5*B7-E7)))
ineq.extend([lcap,remain(sp.eye(DY))])
for a in laa.iq(args.fixed):
 ineq.extend([third(a),remain(a)])
ineq.append(fourth2(sp.eye(DU)))
pdata=defaultdict(list)
def psds():
 for tag,*data in lpd:
  if tag=='basic':
   r,n,f=data
   yield ('pl1',r),n,None,fourth(f)
   yield ('pl2',r),n,None,fourth2(f)
  if tag=='op':
   r,n,f,A,J=data
   if r>int(os.getenv("LR","2")) or n>int(os.getenv("LS","160")):continue
   yield ('plsdp',r),n,None,fourth(f)+right(A/args.fixed)
   if LM<1:yield ('plpos',r),n,None,right(LM*(f@lpl.proj)+(1-LM)*J-A/args.fixed)

 for n,u,a in it.chain(laa.basic(),lamsep.loc(args.fixed)):
  yield 'y1',n,u,third(a)
  yield 'y2',n,u,remain(a)
 for r,n,u,a,t,j in laa.operator(args.fixed):
  yield 'sdp',n,u,third(a)+left(t)
  if LM<1:yield 'pos',n,u,left(LM*(a@laa.proj)+(1-LM)*j-t)
 import sgain
 for t,n,u,a in it.chain(psd(lo,hi,mm),sgain.tests()):
  if np.linalg.norm(a.data)<1e-13:continue
  if n<=args.limit:yield t,n,u,left(a)
 for t,n,u,a in pl.get('core'):
  if n<=args.limitpair:yield t,n,u,right(a)
 for kind in ('p','deg'):
  if (kind=='p' and args.fixed) or (kind=='deg' and (args.regular or args.nodegree)):continue
  for r,key,n,u,a,es in pl.get(kind):
   if n>args.limitpair:continue
   for e in es:
    j,h=(lo,hi) if kind=='p' else (2*mm,.5)
    yield (kind,r,key),n,u,right(e-j*a)
    yield (kind,r,key),n,u,right(h*a-e)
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
rng=np.random.default_rng(1973)
def cutseed(n,u,a):
 om=u%2
 V=(u[None,:]>>np.arange(1,int(np.log2(max(u)))+1)[:,None])&1
 Y=np.vstack([np.eye(n),V,(V+om)%2,((u//2)>0)[None,:],om[None,:]])
 return ((Y[:,:,None]*(1.-Y[:,None,:])).reshape(len(Y),-1)@a)
for t,n,u,a in cb:ineq.append(sp.csr_matrix(cutseed(n,u,a)))
note("conditions",len(ineq),len(cb),list((n,len(x)) for n,x in pdata.items()))
unsigned=[(r,key,n,u,right(a),right(b)) for r,key,n,u,a,b in pl.get('cuts')] if not args.nopaircuts else []
def combined():
 for (_,n,u,a),(_,_,at),(_,_,ar) in zip(cb,rc[::2],rc[1::2]):yield n,u,at,ar,True
 for r,key,n,u,at,ar in unsigned:yield n,u,at,ar,False
seen=set()
def cutupdate(x):
 for n,u,at,ar,signed in combined():
  h=(at@x).reshape(n,n);j=(ar@x).reshape(n,n)
  if h.sum()<1.e-14:continue
  s0=1.-2.*(u%2)
  orig=s0@h@s0 if signed else j.sum()
  choices=rng.integers(-1,2,size=(96,n))
  V=(u[None,:]>>np.arange(0,int(np.log2(max(1,max(u))))+1)[:,None])&1
  y=np.vstack([(1.-2*V),s0,(1-2*V)*s0,rng.integers(2,size=(96,n))*2.-1.,choices])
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
  for row in R:
   b0=row.round(13).tobytes()
   if b0 in seen:continue
   seen.add(b0)
   yield row
# add every graph residual h bound with quadratic u
def residualrows(p):
 import field
 def hi(k,i):return (E(k,i)-2*M(k,i))/p
 def coeff(k,i):
  return [np.ones(len(G)),hi(k,i),hi(k,i)*hi(k,i+1)]
 h0=coeff(0,2);h1=coeff(1,4)
 H=np.stack([lin(v*hi(0,1))*p for v in h0])
 F=field.trial(16)
 D1=lin(E(0,1))
 for z in (1,0):
  Q=np.stack([lin((mm-E(0,1)+M(0,1))*v*t*(1 if z else 2*(Z(0)!=Z(1)))) for v in h0 for t in h1])
  if z:yield F@H+np.einsum('ki,kj->kij',F,F).reshape(len(F),-1)@Q
 # choose coefficients for distinct signs
 V=field.trial(4)
 f,g=V.repeat(len(V),axis=0),np.tile(V,(len(V),1))
 A=np.stack([lin(mm*(Z(0)==Z(1))*v*t) for v in h0 for t in h1])
 B=np.stack([lin((mm-E(0,1))*(Z(0)!=Z(1))*v*t) for v in h0 for t in h1])
 outer=lambda a,b:np.einsum('ki,kj->kij',a,b).reshape(len(a),-1)
 yield (f+g)@H*.5+(outer(f,f)+outer(g,g))@A*.5+outer(f,g)@B
def addrows(rows):
 t=left(sp.csr_matrix(rows)).toarray()
 r=(t@L)@L.T
 off=(t-r)@x0
 r[:,:D]+=off[:,None]
 r=r[np.linalg.norm(r,axis=1)>1.e-10]
 ineq.append(sp.csr_matrix(r))
for t in residualrows(args.fixed):addrows(t)
P=sp.vstack(sum(pdata.values(),[]),format='csr')
pre=None
def solver(warm=None):
 global pre
 H=sp.vstack(ineq,format='csr')
 hz=np.sqrt(np.asarray(H.multiply(H).sum(1)).ravel())
 H=H[hz>1e-12]
 hz=hz[hz>1e-12]
 H=sp.diags(1/hz)@H
 A=sp.vstack([H,P],format='csr')
 note('system',A.shape,A.nnz)
 # precondition with row metric
 AT=A.T
 if pre is None:
  K=(AT@A).toarray()
  pre=(H.shape[0],L.T@K@L+1.e-4*np.eye(L.shape[1]))
 h0,K0=pre
 Z0=H[h0:]@L
 U=la.cholesky(K0+Z0.T@Z0)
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
   dual=d@x0+rem[:D].min()+rem[D:ND-DY-DU].min()+min(0,QGW*(rem[ND-DY-DU:ND-DY].min()+rem[ND-DY:].min()))-rem@x0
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
x=np.load(args.warm) if args.warm else base
if len(x)==U:x=np.r_[x,QGW*(laa.proj@x[:D])]
if len(x)==U+DY:x=np.r_[x[:U],x[-DY:].sum()*(lpl.proj@x[D:U]),x[-DY:]]
import tablesep
spc=tablesep.Test(args.fixed,mm)
sep=lamsep.Lambda(args.fixed,mm)
def project(t):
 r=L@(L.T@t)
 r[:D]+=t@x0-r@x0
 return r
x=solver(x)
if args.reps<1:sys.exit()

import mixD,fieldsip as fieldlp,arccut,arcnew
zarc=arcnew.Arc(args.fixed,n=48)
fieldtest=fieldlp.Test(args.fixed,int(os.getenv("NF","16")))
import fieldvec
fieldvec.vec(fieldtest)
test=mixD.Test(args.fixed,int(os.getenv('GRID','20')),mixD.kinds())
T=arccut.T
pa=args.fixed
ec=T[0,0]
t4=T[3,0]/pa**4
mu=float(os.getenv("MU","1.72"))
band=float(os.getenv("BAND",".02"))
lpc=float(os.getenv("LAM",".60"))
xx=t4-mu*ec
ext2=T[3,3]/pa**8-2*mu*t4+mu*mu*ec
ext1=T[3,4]/pa**8-2*mu*t4+mu*mu*ec
def poirows():
 yield (1-lpc)*band**2*ec+lpc*ext2-ext1
 yield xx+band*ec
 yield band*ec-xx
def priors(t):
 b=np.r_[np.zeros(D),t,np.zeros(DY+DU)]
 r=L@(L.T@b);r0=b@x0-r@x0
 b=r+np.r_[np.zeros(D),np.ones(pl.D)*r0,np.zeros(DY+DU)]
 return b
for t in poirows():
 b=priors(t)
 note("prior",b@x,np.linalg.norm(b))
 ineq.append(sp.csr_matrix(b))
for j in range(args.reps):

 a=[project(z) for z in it.chain(spc.sep(x),sep.sep(x))]
 note("t4",t4@x[D:U]/pa,ext2@x[D:U]/pa,ext1@x[D:U]/pa)
 for t in fieldtest.sep(x[:D]):
  b=np.r_[t,np.zeros(ND-D)]
  r=L@(L.T@b);r0=b@x0-r@x0
  b=r+np.r_[np.zeros(D),np.ones(pl.D)*r0,np.zeros(DY+DU)]
  note('field extra',b@x,np.linalg.norm(b))
  a.append(b)
 for t in test.best(x[D:U])+zarc.sep(x[D:U]):
  b=np.r_[np.zeros(D),t,np.zeros(DY+DU)]
  r=L@(L.T@b);r0=b@x0-r@x0
  b=r+np.r_[np.zeros(D),np.ones(pl.D)*r0,np.zeros(DY+DU)]
  note('extra',b@x, np.linalg.norm(b), np.linalg.norm(t))
  a.append(b)
 if not a or j%6==1:a.extend(list(cutupdate(x)))
 if not a and j==0:x=solver(x);continue
 if not a:note('no new cuts');break
 a=np.vstack(a)
 note('cut update',len(a),min(a@x),np.linalg.norm(a@x))
 ineq.append(sp.csr_matrix(a))
 x=solver(x)
