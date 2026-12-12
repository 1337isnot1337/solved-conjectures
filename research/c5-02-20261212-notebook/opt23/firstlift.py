from markedmom import *
import argparse,sys
from scipy import linalg as la, optimize as so
from collections import defaultdict
ap=argparse.ArgumentParser()
ap.add_argument('--a',type=int,default=50)
ap.add_argument('--low',type=int,default=0)
ap.add_argument('--high',type=int,default=80)
ap.add_argument('--prefix',default='lift')
ap.add_argument('--maxit',type=int,default=195)
ap.add_argument('--reps',type=int,default=6)
ap.add_argument('--nnewt',type=int,default=14)
ap.add_argument('--lite',action='store_true')
ap.add_argument('--cold',action='store_true')
ap.add_argument('--nocut',action='store_true')
args=ap.parse_args()
assert N==5
PNT=[args.low/1000.,args.high/1000.]
mass=args.a/100.
mm=.08
V=[(mm-mass*u)/(1.-mass) for u in PNT]
up=8./47
D0=D
D=2*D
p=np.tile(p,2)
base=w*.50**(p[:D0]*10)*2.4**(alpha*5)*.23**(mono*10)
base=np.tile(base,2)/(2*base.sum())
(Q5,D5,A5,F5,I5,Z5),(Q4,P4,T4,A4),(q4,f4,a4),(q5,d5,a5,f5,i5,z5)=get('local')
def ep(A,k):
 Z=sp.csr_matrix(A.shape)
 return sp.hstack([A,Z] if k==0 else [Z,A],format='csr')
def join(a,b):
 return sp.hstack([a,b],format='csr')
def classes(r,dist=False,hide=False):
 h=hcode(r,hide);q=np.unique(h)
 return list(map(int,np.unique(rt(r,q,dist,hide))))
s4=classes(4,True);s3=classes(3)
h4=classes(4,True,True);h3=classes(3,False,True)
h3a=classes(3,True,True);h1=classes(1,True,True)
beq=[];eq=[]
for k in (0,1):
 beq.append(ep(A5-mass*Q5,k));eq.extend([(k,'mass',v) for v in s4])
beq.append(join(*[f4+(2*u*mass-mm)*q4 for u in PNT]))
eq.extend([(-1,'stat',v) for v in h3])
rawB=sp.vstack(beq,format='csr')
assert len(eq)==rawB.shape[0]
B=np.vstack([np.ones(D),rawB.toarray()])
B=B[np.linalg.norm(B,axis=1)>1.e-12]
b=np.eye(1,len(B))[0]
s=1/np.linalg.norm(B,axis=1)
B*=s[:,None];b*=s
u,e,v=la.svd(B,full_matrices=True)
rk=np.sum(e>1e-9)
x0=v[:rk].T@((u[:,:rk].T@b)/e[:rk])
L=v[rk:].T
note('equality rank',rk, np.linalg.norm(B@x0-b),'nvar',L.shape)
ineq=[sp.eye(D)];scalar=[(0,'trivial',j) for j in range(D)]
def linear(t,A,c,k=-1,*aux):
 assert A.shape[0]==len(c)
 ineq.append(A);scalar.extend([(k,t,x,*aux) for x in c])
for k in (0,1):
 linear('max',ep(A5-D5,k),s4,k)
 linear('high',ep(.32*Q4-P4,k),s3,k)
 linear('mono',ep(D5-2*F5,k),s4,k)
 linear('side',ep(T4-mm*Q4,k),s3,k)
 if args.low or args.high<80:
  linear('minbox',ep(D5-2*V[1]*Q5+2*(V[1]-PNT[0])*Z5,k),s4,k)
  linear('statlo',ep((mm-2*mass*PNT[0])*q4-f4,k),h3,k)
  linear('stathi',ep(f4-(mm-2*mass*PNT[1])*q4,k),h3,k)
linear('min',join(*[D5-2*v*Q5+2*(v-u)*Z5 for u,v in zip(PNT,V)]),s4)
linear('sl',join(*[v*(q5-z5)-f5 for v in V]),h4)
linear('sh',join(*[f5+i5-v*(q5-z5) for v in V]),h4)
if not args.lite:
 (q,d,d2,s2),(m,t,h2,hx)=em()
 linear('other',join(*[d2-2*u*d-s2 for u in PNT]),h3a)
 for h in [0,2,4,6,8]:
  c=h/100.
  linear('square',join(*[s2-d2+4*u*d+(4*c*c-8*c*u)*q for u in PNT]),h3a,-1,h)
 for h in range(2,25):
  c=h/50.
  linear('fourth',join(*[c**3*(t-2*u*m)-1.5*c*c*h2+.5*hx for u in PNT]),h1,-1,h)
pdata=defaultdict(list)
blocks=defaultdict(list)
def psds():
 for r,key,n,u,a in get('core'):
  for k in (0,1):yield (k,'core',r,key),n,u,ep(a,k)
 for r,key,n,u,a,es in get('degree'):
  e=es[0]
  for j in range(r):
   t,f=es[1+2*j:3+2*j]
   d0=PNT if (key>>(2*j))%4==0 else V
   yield (-1,'min',r,key,j),n,u,join(*[t-2*d*a for d in d0])
   for k in (0,1):
    yield (k,'max',r,key,j),n,u,ep(e-t,k)
    yield (k,'mono',r,key,j),n,u,ep(t-2*f,k)
 for r,key,n,u,a,es in get('p'):
  for k in (0,1):
   yield (k,'high',r,key),n,u,ep(.32*a-es[0],k)
   yield (k,'side',r,key),n,u,ep(es[1]-mm*a,k)
 if not args.lite:
  for r,key,n,u,(a,f,h) in get('station'):
   yield (-1,'sl',r,key),n,u,join(*[v*a-f for v in V])
   yield (-1,'sh',r,key),n,u,join(*[f+h-v*a for v in V])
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
 unsigned.append((r,key,n,u,a,2*mm*b-a,up*b-a))
seen=set()
def cutupdate(x):
 count=0
 for r,key,n,u,at,ar,aj in unsigned:
  h=(at@x).reshape(n,n);j=(aj@x).reshape(n,n)
  if h.sum()<1.e-14:continue
  s0=1.-2.*(u%2)
  orig=(ar@x).sum()
  choices=rng.integers(-1,2,size=(56,n))
  V=(u[None,:]>>np.arange(0,int(np.log2(max(1,max(u))))+1)[:,None])&1
  C=1.-2.*((np.arange(8)[:,None]>>(u%4)[None,:])&1)
  y=np.vstack([C,(1.-2*V),s0,(1-2*V)*s0,rng.integers(2,size=(56,n))*2.-1.,choices])
  z=1.-np.abs(y)
  mid=len(y)-len(choices) if not args.nocut else len(y)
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
  R=(U[:,:,None]*U[:,None,:]).reshape(len(U),-1)@at
  R+=(Z[:,:,None]*Z[:,None,:]).reshape(len(U),-1)@aj-np.asarray(ar.sum(axis=0))
  for j0 in np.argsort(R@x)[:12]:
   row=R[j0]
   b0=row.round(13).tobytes()
   if b0 in seen:continue
   seen.add(b0)
   for k in (0,1):
    scalar.append((k,'cut',r,key,u,U[j0]))
    ineq.append(ep(sp.csr_matrix(row),k))
   count+=1
 return count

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
   if final:note('density',p@x)
   np.save(args.prefix,x)
   if k==1:
    import pickle
    with open(args.prefix+'-raw','wb') as txt:
     pickle.dump((args,rawH,rawB,[scalar[j] for j in keep],eq,[(n,blocks[n]) for n in blocks],z,g,hz,x),txt,protocol=5)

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
 if sol.fun>eps*1.e-27 and j>0 and args.nnewt>0:y=newton(y,args.nnewt)
 grad(y,True)
 return x0+F@y


x=np.r_[np.load('bound060.npy'),np.load('bound020.npy')]/2.
if not args.cold:
 for f0 in ('bound060','bound040','bound075','bound020','mark45'):
  cutupdate(np.load(f0+'.npy'))
x=np.load('lift50.npy')
cutupdate(x[:D0]);cutupdate(x[D0:])
note('seed',len(seen))
for j in range(args.reps):
 x=solver(x)
 a=cutupdate(x[:D0])+cutupdate(x[D0:])
 note('new cuts',a,'weights',x[:D0].sum(),x[D0:].sum())
 if not a:break
