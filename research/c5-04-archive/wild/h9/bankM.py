from covh import *
from nocat import trans
from markpy import schur
from pathlib import Path
import subprocess

def choices(k):
 for a in range(k+1):
  for b in range(k+1-a):
   for c in range(k+1-a-b):
    yield (a,b,c,k-a-b-c)
@cache
def bank(n,typ,cap):
 nm='tri%d_%d_'%(n,cap)+'_'.join(map(str,typ))+'.dat'
 if n==39 and typ==(4,)+(2,)*8 and cap==2:nm='tri39.dat'
 if not Path(nm).exists():
  with open(nm,'w')as out:subprocess.run(['./tri',str(cap),*map(str,typ)],check=True,stdout=out)
 D=defaultdict(int)
 for line in open(nm):
  *r,k=map(int,line.split())
  D[tuple(r)]+=n*(n-1)*k
 for shared in range(cap+1):
  ext=[(3*x,3*y)for x in range(cap-shared+1)for y in range(cap-shared+1-x)]
  for (u,v),(w,x)in product(ext,repeat=2):
   if sum(z%2 for z in (u,v,w,x,3*shared))>1:continue
   for r in range(3):
    q=(3-r)%3
    for a,b,c,d in choices((n-u-v-w-x-3*shared-2*q-2*r)//3):
     vec=(3*a+r,3*b+q,u,3*c+q,3*d+r,v,w,x,3*shared)
     if sum(z%2 for z in vec)==1:
      D[vec]+=n*factorial(n//2)//prod(factorial(z//2)for z in vec)
 X=np.array(list(D),np.int16)
 assert np.all(X.sum(axis=1)==n)
 y=np.array(list(D.values()),float)
 ff=np.array([factorial(j)for j in range(n+1)],float)
 F=ff[X].prod(axis=1)
 return X,y*F,ff
@cache
def configs(n,h,cap):
 t=(n-h)//3
 return tuple((u,k)for k in range(min(t,cap)+1)for u in range(t+1-k))
@cache
def kernel(n,h,typ,cap,a,b):
 if a>b:return kernel(n,h,typ,cap,b,a).transpose(0,2,1)
 X,Y,ff=bank(n,typ,cap)
 t=(n-h)//3;labels=configs(n,h,cap)
 N=len(labels);out=[]
 idx=np.full((t+1,t+1),-1,int)
 for i,(j,k)in enumerate(labels):idx[j,k]=i
 for l in range(min(a,b)+1):
  r=np.array([h-a-b+l,b-l,0,a-l,l,0,0,0,0])
  ok=(X[:,4]>=l)&(X[:,3]>=a-l)&(X[:,1]>=b-l)&(X[:,0]>=r[0])&(X[:,4]%3==l%3)
  w=(X[ok]-r)//3
  assert (w>=0).all() and np.all(w.sum(axis=1)==t)
  y=Y[ok]*ff[t]/(ff[w].prod(axis=1)*ff[n])
  # factorials cancel: residual r! from numerator and denominator, free slots t!
  u=idx[w[:,3:6].sum(axis=1),w[:,6:9].sum(axis=1)]
  v=idx[w[:,1::3].sum(axis=1),w[:,2::3].sum(axis=1)]
  assert min(u.min(initial=0),v.min(initial=0))>=0
  out.append(np.bincount(u*N+v,weights=y,minlength=N*N).reshape(N,N))
 return np.tensordot(trans(h,a,b)[1],np.stack(out),axes=1)
@cache
def muvec(n,h,a,cap):
 t=(n-h)//3
 def one(u,k):
  v=(n-a-3*(u+k),a+3*u,3*k)
  if sum(x%2 for x in v)!=1:return 0
  return n*comb(t,u)*comb(t-u,k)*factorial(n//2)*prod(factorial(x)//factorial(x//2)for x in v)/factorial(n)
 return np.array([one(*x)for x in configs(n,h,cap)])
def lift(n,h,typ,cap,raw,r,K,common,ver=False):
 conf=configs(n,h,cap);t=(n-h)//3
 # C and C pair rows at zero. Outside pure marked witnesses at all relevant sizes
 extinct=[(0,x)for x in range(len(conf))if conf[x]!=(0,0)] if not r else []
 for a in {a for a,_ in raw if a}:
  extinct+=[(a,i)for i,(j,k)in enumerate(conf)if k>0]
 zkeys=sorted({a for a,_ in extinct})
 if not zkeys:return K
 for a in {a for a,_ in raw}: 
  if a not in zkeys:raise ValueError(a)
 N=len(conf);rows=[(a,i)for a in zkeys for i in range(N)]
 # project all features
 ix=np.array([rows.index(z)for z in extinct])
 G=np.block([[kernel(n,h,typ,cap,a,b)[r]for b in zkeys]for a in zkeys])
 M=np.array([[(0 if a!=b or conf[j][1] else (1-2*conf[j][0]/t)if p=='M'else int(p=='U'or conf[j][0]==0))for b,j in rows] for a,p in raw],float)
 if r==0:M[0]/=n
 W=G[ix][:,ix];V=(M@G)[:,ix]
 B=M@G@M.T
 A=schur(B,V,W)
 if K is None:return A
 if ver or abs((K-A).min(initial=0))>1:
  print('lift',h,r,len(ix),np.round(np.diag(K),6),np.round(np.diag(A),6),'ratio',np.round(np.diag(A)/np.diag(K),4),flush=True)
 eig=np.linalg.eigvalsh(K-A)
 if eig.min(initial=0)<-1e-6 or np.linalg.eigvalsh(A).min(initial=0)<-1e-6:raise ValueError(('PSD',h,r,eig,K,A))
 return A
def adjust(n,h,typ,raw,r,K,common,ver):
 if r>9:return K
 return lift(n,h,typ,2,raw,r,K,common,ver)
def test(n,tp,cap):
 from esig39 import atomcell
 for h in [6,9,12,18,24,36]:
  t=(n-h)//3
  conf=configs(n,h,cap)
  for a in range(0,min(h//2,9)+1,3):
   u=muvec(n,h,a,cap)
   if not a:continue
   for b in range(a,min(h//2,9)+1,3):
    v=kernel(n,h,tp,cap,a,b)
    old=np.stack([atomcell(n,h,tp,a,b,l)for l in range(a+1)])
    old=np.tensordot(trans(h,a,b)[1],old,axes=1)
    assert abs(v[:,:t+1,:t+1]-old).max()<1e-6,(h,a,b)
   A=kernel(n,h,tp,cap,0,a)[0]
   assert abs(A[0]/n-u).max()<1e-7,(h,a,u,A[0])
  print('pass',h,flush=True)
if __name__=='__main__':test(39,(4,)+(2,)*8,2)

