from marked import *
def independents(u):
 def comp(a,b):return ((a//4)&(b//4))!=0 or a%4==b%4==0
 def enum(R,P,X):
  if not P and not X:yield sorted(R);return
  while P:
   i=P.pop()
   yield from enum(R+[i],{j for j in P if comp(u[i],u[j])},{j for j in X if comp(u[i],u[j])})
   X.add(i)
 yield from enum([],{i for i in range(len(u)) if comp(u[i],u[i])},set())
def pool(n,u):
 for r in independents(u):
  t=np.setdiff1d(np.arange(n),r)
  if len(t)>12:continue
  y=np.zeros((1<<(len(t)-1),n))
  y[:,t]=1.-2.*((np.arange(len(y))[:,None]>>np.arange(len(t))[None,:])&1)
  yield r,y
def build_adapt():
 data={(r,key):(n,u,a,b) for r,key,n,u,a,b in get('cuts')}
 for r in range(N-2):
  for key,x in rooted(r):
   n,u,a,b=data[r,key]
   o=pool(n,u);pool1=list(o)
   if not pool1:continue
   u0=flags(r,[r],x)
   i=np.searchsorted(u,u0)
   j=np.searchsorted(u,flags(r,[r+1],x))
   subset=np.nonzero(E(r,r+1,x))[0]
   y=x[subset]
   v=hx=flags(r,[r+2],y)
   v=hx*2+E(r,r+2,y)
   matrices=[]
   if r+4<=N:
    w=flags(r,[r+3],y)*2+E(r,r+3,y)
   else:w=None
   for l in range(n):
    k=np.nonzero(i[subset]==l)[0]
    if k.size==0:matrices.append(None);continue
    v1,h1=np.unique(v[k],return_inverse=True);q=len(v1)
    active=y[k]
    v2=mat(h1*n+j[subset[k]],active,n=q*n)
    if w is not None:
     h2=np.searchsorted(v1,w[k])
     b1=mat(h1*q+h2,active,n=q*q)
    else:b1=None
    h3=mat(np.searchsorted(u,hx[k])*n+j[subset[k]],active,E(r,r+2,active),n*n)
    matrices.append((v1,q,v2,b1,h3))
   yield (r,key,n,u,a,b,matrices,pool1)
def get_adapt():
 path=Path(prefix+'-adapt')
 if not path.exists():
  t=list(build_adapt())
  with open(path,'wb') as f:pickle.dump(t,f,protocol=5)
 with open(path,'rb') as f:return pickle.load(f)
def separate(ctx,x,mm=.08,cap=.5,verbose=False):
 for r,key,n,u,a,b,parts,pats in ctx:
  H=(a@x).reshape(n,n)
  den=.5*H.sum()-mm*(b@x).sum()
  moments=[]
  for block in parts:
   if block is None:moments.append((np.zeros((n,n)),np.zeros((n,n)),None));continue
   v,q,V,Q,T=block
   J=(T@x).reshape(n,n)/cap
   if Q is None:moments.append((J,np.zeros_like(J),None));continue
   Q0=(Q@x).reshape(q,q)
   V0=(V@x).reshape(q,n)
   d,B=np.linalg.eigh(Q0)
   G=(B*(1./np.maximum(d,max(1.e-12,d[-1]*1.e-8))))@(B.T@V0)
   G/=max(1.,np.max(abs(G))/100.)
   moments.append((J,G.T@(2*V0-Q0@G),G))
  best=1.
  for ind,U in pats:
   val=den+.5*(U*(U@H)).sum(1)
   actions=[]
   for i in ind:
    J,C,G=moments[i]
    f=U@H[i]
    gains=[f,-f,(U*(U@J)).sum(1),(U*(U@C)).sum(1)]
    val-=np.max(gains,axis=0);actions.append(np.argmax(gains,axis=0))
   best=min(best,val.min())
   for k in np.argsort(val)[:4]:
    if val[k]>=-1.e-12:break
    h=U[k]
    row=.5*(np.outer(h,h).ravel()@a+np.asarray((a-2*mm*b).sum(axis=0)).ravel())
    for i,z in zip(ind,actions):
     if z[k]<2:
      row-=(1.-2.*z[k])*(h@a[i*n:(i+1)*n])
      continue
     v,q,V,Q,T=parts[i]
     if z[k]==2:row-=(np.outer(h,h).ravel()@T)/cap
     else:
      y=moments[i][2]@h
      row+=np.outer(y,y).ravel()@Q-2*np.outer(y,h).ravel()@V
    assert abs(row@x-val[k])<1.e-9,(row@x,val[k])
    yield row
  if verbose:note('minimum',r,key,n,len(pats),round(best,10),round(best/max(H.sum(),1.e-15),8))
if __name__=='__main__':
 import sys
 ctx=get_adapt()
 note('built',len(ctx))
 for f in sys.argv[1:]:
  y=np.load(f)
  a=list(separate(ctx,y,verbose=True))
  note('violations',len(a), np.min(np.array(a)@y) if a else None)
