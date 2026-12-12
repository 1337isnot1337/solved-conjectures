import lamarg as laa
import plcache as pl
from plainfast import *
import pickle
def packed(g):
 t=np.nonzero(np.bincount(g))[0]
 k=np.zeros(int(t.max())+1,np.int32);k[t]=np.arange(len(t))
 return t,k[g]
ug=tf(7).astype(np.int32)
uk,uc=packed(canonical(7,ug,True))
uw=np.bincount(uc)
UD=len(uw);ui=np.arange(len(uc))
proj=next(iter(list(pl.get('local'))[1:]))[0]
assert proj.shape==(UD,D)
def ma(a,s=ui,v=1,n=None):
 if n is None:n=int(a.max())+1
 return sp.coo_matrix((v/uw[uc[s]],(a,uc[s])),shape=(n,UD)).tocsr()
def rootmark(r,gg=ug,anchors=1):
 h=hh(r,gg)
 t,d=packed(h)
 l=t.copy()
 for _ in range(r+2):
  old=l.copy()
  for j in range(anchors+1,r):
   p=list(range(r));p[j-1],p[j]=j,j-1
   l=np.minimum(l,permute(l,p))
  if np.all(l==old):break
 # exact
 l=t.copy()
 for a in it.permutations(range(anchors,r)):
  np.minimum(l,permute(t,tuple(range(anchors))+a),out=l)
 return l[d]
def generate():
 # overlap
 z,u=packed(rootmark(5))
 _,y=packed(rootmark(5,s.G[laa.I]))
 yield 'eq',ma(u),laa.markmat(y)
 for j in (0,1):
  _,a=packed(rootmark(6,anchors=j+1))
  yield 'degree',ma(a),ma(a,v=E(j,6,ug))
 for r in (1,3,5):
  h=hh(r,ug);t,z=packed(rootmark(r))
  for key in t:
   J=ui[h==key];g=ug[J]
   k=(7-r)//2
   i=ff(r,range(r,r+k),g)
   j=ff(r,range(r+k,7),g)
   v,c=packed(i);n=len(v)
   yield 'basic',r,n,ma(c*n+np.searchsorted(v,j),J,1,n*n)
 def op(r,x,a,g):
  def flags(q):
   v=0
   for i in range(r):
    for j in (x,)+q:v=2*v+E(i,j,g)
   for i,j in it.combinations((x,)+q,2):v=2*v+E(i,j,g)
   return v
  return np.minimum.reduce([flags(q) for q in it.permutations(a)])
 for r in (0,2,4,6):
  note('op',r)
  k=(6-r)//2
  # assign mark to r
  p=tuple(range(1,r+1))+(0,)+tuple(range(r+1,7))
  z=permute(ug,p)
  h=hh(r,z)
  a=range(r+1,r+k+1);b=range(r+k+1,7)
  for key,sel in rooted(r):
   J=ui[h==key];g=z[J]
   i=op(r,r,a,g);j=op(r,r,b,g)
   v,ii=packed(i);n=len(v);jj=np.searchsorted(v,j)
   f=ma(n*ii+jj,J,1,n*n)
   d=np.zeros(v.max()+1,np.int32)
   d[v]=np.arange(n)
   g=G[sel]
   i=d[op(r,r,a,g)]
   j=d[op(r,7,b,g)]
   ij=n*i+j
   A=mat(ij,sel,E(r,7,g),n*n)
   B=mat(ij,sel,1,n*n)
   yield 'op',r,n,f,A,B
def data():
 path='lpl7.dat'
 if Path(path).exists():
  with open(path,'rb') as f:return pickle.load(f)
 z=list(generate())
 with open(path+'.tmp','wb') as f:pickle.dump(z,f,protocol=5)
 os.rename(path+'.tmp',path)
 return z
if __name__=='__main__':
 import sys
 x=np.load(sys.argv[1])
 y=x[-laa.DY:];v=x[s.D:s.D+D]
 z=proj@v
 note('proj',UD,len(ug),z.sum(),z.min())
 for tag,*t in data():
  if tag=='eq':
   a,b=t
   note('link',np.linalg.norm(a@z-b@(laa.proj@x[:s.D])))
  if tag=='degree':
   a,b=t
   note('deg',a.shape,np.linalg.norm(b@z-.29*(a@z)))
  if tag in ('basic','op'):
   r,n,f=t[:3]
   H=(f@z).reshape(n,n)
   assert abs(H-H.T).max()<1.e-9 and np.linalg.eigvalsh(H)[0]>=-1.e-8
   if tag=='op':
    A,B=t[3:]
    assert abs((A@v).sum()-.29*H.sum())<1e-8
    a=np.linalg.eigvalsh(.648*H+(A@v).reshape(n,n)/.29)[0]
    b=np.linalg.eigvalsh(.60*H+((.40*B-A/.29)@v).reshape(n,n))[0]
    if min(a,b)<-1.e-8:note('viol',r,n,a,b)
 note('done')

