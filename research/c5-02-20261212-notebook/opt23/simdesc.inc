ineq=[sp.eye(D)]
labels=[('nonneg',i) for i in range(D)]
def add(rows,desc):
 A=sp.csr_matrix(rows)
 assert len(desc)==A.shape[0]
 ineq.append(A)
 labels.extend(desc)
import three
add(np.array(three.three(mm)[0].sum(axis=0)),[('second',)])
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

