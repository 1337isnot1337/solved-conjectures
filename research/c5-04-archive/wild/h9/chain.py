from covh import *
import cvxpy as cp
from itertools import combinations
N=45
def trans(h,a,b):
 ls=np.arange(min(a,b)+1)
 prob=np.array([comb(a,l)*comb(h-a,b-l)/comb(h,b)for l in ls])
 vs=[]
 for r in ls:
  v=(ls-min(a,b)/2)**r
  for y in vs:v=v-y*((v*y)@prob)/((y*y)@prob)
  v=v/np.sqrt((v*v)@prob*(comb(h,r)-(comb(h,r-1)if r else 0)))
  vs.append(v)
 return np.stack(vs,axis=1),np.stack(vs,axis=0)*prob[None,:]*np.array([(comb(h,r)-(comb(h,r-1)if r else 0))for r in ls])[:,None]
trans=cache(trans)
def jj(h):return [i for i in range(3,h//2+1,3)]
def sub(h,r):return [i for i in jj(h)if i>=r and (i*2<h or r%2==0)]
def augment(h,a,b,k,x,y):
 # two children sets A,B overlap k, add the distinguished triple if x,y then complement if needed
 p,q,z=a+3*x,b+3*y,k+3*x*y
 if p*2>h:p,z=h-p,q-z
 if q*2>h:q,z=h-q,p-z
 return p,q,z
def arm(h,a,x):
 p=a+3*x
 return (p,x*3) if 2*p<=h else (h-p,3-x*3)
def anchors():
 from block import I,X,E,G
 xs=np.array([[int(j>>idx&1)for idx in range(9)] for j in sorted(sum(1<<i for i in q)for q in combinations(range(9),3))])
 b=X.sum(axis=1)
 point=X@xs
 g=[]
 for k in range(28,43):
  z=point[b<=k].copy()
  v=b[b<=k]
  for j in range(3*(k-28)):
   v0=np.where(3*(k-v)>j)[0]
   z[v0,z[v0].argmin(axis=1)]+=1
  # projection l2 per coordinate
  g.append(np.min((z*z).sum(axis=1)-k*k)/21/84)
 return g
def scalar(x):return cp.reshape(x,(1,1),order="F")
def row(a):return cp.hstack([scalar(x)for x in a])
def matrix(l):return cp.vstack([row(v)for v in l])
class Pass:
 def __init__(self,h,cons,typ,n=45):
  self.h=h;self.c=cons
  types,g,mu,C,M=compute(n,h)
  i=types.index(typ)
  t=(n-h)//3
  a=jj(h)
  v=np.array([[int(k==j) for k,l in g]for j in a])
  m=v@mu;c=v@C[i]@v.T
  # regress square using all exterior counts
  corr=C[i,:t,:t]+np.outer(mu[:t],mu[:t])
  cross=np.vstack([mu[:t],v@C[i,:,:t]+np.outer(m,mu[:t])])
  raw=np.zeros((1+len(m),1+len(m)))
  raw[1:,1:]=c;raw+=np.outer(np.r_[1,m],np.r_[1,m])
  self.total=raw-cross@np.linalg.solve(corr,cross.T)
  self.H={};self.idx={};self.blocks={};self.full={}
  for r in range(h//2+1):
   s=sub(h,r)
   if not s:continue
   z=[(b,x)for x in 'BU' for b in s]
   if r==0:z=[(0,'P')]+z
   self.idx[r]={v:u for u,v in enumerate(z)}
   self.H[r]=cp.Variable((len(z),len(z)),symmetric=True)
   cons+=[self.H[r]>>0]
   A=[i for i in range(len(z))if z[i][1]!='B']
   x=self.H[r][A,:][:,A]
   self.blocks[r]=x
   if r==0:K=self.total
   else:K=np.array([[trans(h,u,w)[1][r]@np.array([M[min(u,w),max(u,w),l][i]for l in range(min(u,w)+1)]) for w in s]for u in s])
   self.full[r]=K
   cons+=[cp.psd_wrap(K-x)>>0]
  self.p=self.H[0][0,0]
  MM={}
  for b in a:
   u=self.m(b,'U');bb=self.m(b,'B')
   cons+=[self.p>=bb,bb>=0,u>=bb,self.x(b,b,b,'B','B')==bb,self.x(b,b,b,'U','B')==u]
   for d in a:
    for l in range(0,min(b,d)+1):
     if 2*d==h and 2*l>b:continue
     if 2*b==h and 2*l>d:continue
     bb0=self.x(b,d,l,'B','B')
     ub=self.x(b,d,l,'U','B')
     uu=self.x(b,d,l)
     bu=self.x(b,d,l,'B','U')
     cons+=[bb0>=0,bb0<=bb,bb0>=bb+self.m(d,'B')-self.p,ub>=bb0,
            ub-bb0<=u-bb,uu>=ub+bu-bb0]
     if b<=d:cons+=[uu<=M[b,d,l][i]]
  if h==6:cons+=[self.m(3,'B')==self.p]
  if h==9:
   # hitting every partition
   f=self.x(3,3,0,'B','B');m0=self.m(3,'B')
   cons+=[3*m0-2*f<=self.p,3*m0-3*f>=0,3*f-6*m0+3*self.p>=0]
   # probability by #bad triples
   wt=cp.Variable(57,nonneg=True);self.dist=wt
   fr=np.arange(28,85)/84
   cons+=[cp.sum(wt)==self.p,wt@fr==m0,wt@(fr*fr)==self.H[0][1,1]]
   cons+=[wt[:15]@anchors()<=self.H[1][0,0]]
   e=np.arange(28,85);M2=np.maximum(9*e-216,np.maximum(150,(420-3*e)/2))
   M2[:12]=168
   cons+=[wt@M2<=756*self.x(3,3,2,'B','B')]
   cons+=[self.x(3,3,0,'B','U')>=self.m(3,'U')-(self.p-m0)*.5*2-self.m(3,'U')*.5-10*self.p]
  self.vars=a
 def m(self,a,k='U'):return self.H[0][0,self.idx[0][a,k]]
 @cache
 def x(self,b,d,l,p='U',q='U'):
  coeff=trans(self.h,b,d)[0][l]
  return sum(y*self.H[r][self.idx[r][b,p],self.idx[r][d,q]]for r,y in enumerate(coeff) if r in self.idx and (b,p)in self.idx[r]and(d,q)in self.idx[r])
 def project(self,child):
  h=self.h;c=self.c
  c+=[self.p-self.m(3,'B')==child.p]
  def cond(a,b,l):
   return sum(self.x(*augment(h,a,b,l,x,y))for x in (0,1)for y in (0,1))
  def avg(a):
   return sum(self.m(arm(h,a,x)[0])for x in (0,1))
  def bad(a):
   return sum(self.x(3,*arm(h,a,x),'B','U')for x in (0,1))
  for a in child.vars:
   c+=[child.m(a)==avg(a)-bad(a)]
   for b in child.vars:
    if b<a:continue
    for l in range(a+1):
     c+=[child.x(a,b,l)<=cond(a,b,l)]
  for r,mat in child.blocks.items():
   v=sub(h-3,r)
   def el(a,b):
    return sum(f*cond(a,b,l)for l,f in enumerate(trans(h-3,a,b)[1][r]))
   z=[[el(a,b)for b in v]for a in v]
   if not r:
    z=[[self.p]+[avg(b)for b in v]]+[[avg(a)]+row for a,row in zip(v,z)]
   c+=[cp.psd_wrap(matrix(z)-mat)>>0]
def run(typ,H=12,n=45):
 p0={6:.06648,9:.1455,12:.2149,15:.2792,18:.335}
 c=[];groups={}
 t=cp.Variable()
 for h in range(6,H+1,3):
  x=Pass(h,c,typ,n);groups[h]=x
  if h>6:x.project(groups[h-3])
  c+=[x.p>=t*p0[h]]
 obj=cp.Problem(cp.Maximize(t),c)
 v=obj.solve(solver='CLARABEL')
 print('result',typ,H,v,'status',obj.status,'constraints',len(c))
 for h,x in groups.items():
  print('h',h,'p',x.p.value, 'b,u',[(round(x.m(a,'B').value/x.p.value,4),round(x.m(a).value/x.p.value,4))for a in x.vars])
  if h==9:print('dist',[(j+28,round(u/x.p.value,4))for j,u in enumerate(x.dist.value)if u>1e-6])
if __name__=='__main__':
 for h in map(int,sys.argv[1:]):run((23,),h)

