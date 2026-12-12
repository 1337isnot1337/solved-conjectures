from nocat import trans
from covh import *
from math import sqrt
from collections import Counter
def parts(n,m=1):
 if n==0:yield ()
 for k in range(m,n+1):
  for p in parts(n-k,k):yield (k,*p)
@cache
def types9():
 out=[]
 for p in parts(9):
  for a in sorted(set(p)):
   t=list(p);t.remove(a);row=(a,*t)
   Q=Counter((sum(k*v for k,v in zip(row,vals)),vals[0]) for vals in product((0,1),repeat=len(row)))
   M=np.array([Q[i,0]+Q[i,1]for i in range(1,5)])
   D=np.array([Q[i,1]for i in range(1,5)])
   out.append((row,M,D))
 return out
@cache
def jointall(n,typ):
 d=defaultdict(float)
 for (s,b,i,j,k),cnt in supports(typ).items():
  a=2*s-i
  inner=b-(i+j==2)
  across=2*(s-b)-(i+j==1)
  outer=(n+1)//2-2*s+b-(i+j==0)
  for z in range(1,n):
   for u in range(min(z//2,inner)+1):
    for v in range(max(0,z//2-u-outer),min(across,z//2-u)+1):
     w=z//2-u-v
     l=2*u+v+(z%2)*j
     d[a,z,l]+=cnt*comb(inner,u)*comb(across,v)*comb(outer,w)
 return d
@cache
def cov9(n,typ,a,b):
 h=9;t=(n-h)//3
 d=jointall(n,typ)
 K=np.zeros((min(a,b)+1,t+1,t+1))
 for l in range(len(K)):
  for k,((i,j),coeff,u)in cells(n,h,a,b,l).items():
   K[l,i,j]+=n*coeff*((n-1)*d[k]+u)
 return np.tensordot(trans(h,a,b)[1],K,axes=1)
def inside9(L,typ):
 n=L.n;sy=L.sy;t=(n-9)//3
 # conditional means of all projection sizes, with a common point for the star group
 groups=[];counts=[]
 for band,H,U,I in L.byband:
  mass=H[0][0,0]
  N=np.array([sy.var(('types',band,i))for i in range(len(types9()))])
  counts.append(N);sy.ge.extend(N)
  sy.eq.append(N.sum(axis=0)-n*mass)
  Ms=np.stack([m for s,m,d in types9()]).T@N
  Ds=np.stack([d for s,m,d in types9()]).T@N
  for u,c in ((1,9),(2,36)):
   num=np.array([s.count(u)for s,m,d in types9()])@N
   sy.ge.append(num-c*mass)
   if band==28:
    dd=np.array([int(s[0]==u)for s,m,d in types9()])@N
    sy.ge.extend((dd-u*c*mass/9,num-dd-(9-u)*c*mass/9))
  # the root mate and each ordinary pair count a size-one and size-two component
  sy.eq.append(Ms[2]-84*H[0][0,2])
  if band==28:
   sy.eq.append(Ds[2]-84*(H[0][4,2]+H[1][4,2]))
  groups.append((band,H,Ms,Ds))
 rawvalues=[(a,'U')for a in range(1,5)]+[(3,'E')]
 sig=np.arange(1,5)/9
 c9=np.array([comb(9,a)for a in range(1,5)])
 for r in (0,1):
  feat=([(0,'P')]if not r else [])+rawvalues+([(0,'C',j)for j in range(1,t+1)]if not r else [])
  def vector(a):
   if a[0]==0:return np.arange(t+1)==a[2]
   return np.ones(t+1)if a[1]=='U'else np.arange(t+1)==0
  def price(a,b):
   if b[1]=='P':a,b=b,a
   if a[1]=='P':
    if b[1]=='P':return 1.
    return sum(v*n*comb(t,j)*comb(n//2,(b[0]+3*j)//2)/comb(n,b[0]+3*j)for j,v in enumerate(vector(b)))
   return vector(a)@cov9(n,typ,a[0],b[0])[r]@vector(b)
  K=np.array([[price(a,b)for a in feat]for b in feat])
  if not r:
   u=K[-t:,-t:];v=K[:-t,-t:]
   K=K[:-t,:-t]-v@np.linalg.solve(u,v.T)
  assert np.linalg.eigvalsh(K).min()>-1e-7
  G=K[:,:,None]*sy.one
  for band,H,M,D in groups:
   mass=H[0][0,0]
   m=len(K)
   # common rows P (or unit point flag), U3, E
   keys=([0]if r==0 else [4]if band==28 else [])+[2,3]
   extra=[0,1,3]if r else [1,2,4]
   keep=[i for i in range(m) if i not in extra];flag=int(r and band==28)
   dim=m+flag
   Q=np.zeros((dim,dim,len(sy.one)))
   ix=([m]if flag else [])+keep
   for i,x in enumerate(keys):
    for j,y in enumerate(keys):
     Q[ix[i],ix[j]]=H[r][x,y]*(sqrt(9/2)if x==4 else 1)*(sqrt(9/2)if y==4 else 1)
   for k,i in enumerate(extra):
    a=i+1 if r else i
    for j in extra[:k+1]+keep[-2:]:
     Q[i,j]=Q[j,i]=sy.var(('in9',r,band,i,j))
    if not r:
     Q[i,0]=Q[0,i]=M[a-1]/c9[a-1]
    elif flag:
     p=sig[a-1];Q[i,m]=Q[m,i]=(D[a-1]-p*M[a-1])/c9[a-1]/sqrt(p*(1-p))
   G-=Q[:m,:m]
   sy.psd.append((('in9',band,r),Q))
  sy.psd.append((('out9',r),G))

