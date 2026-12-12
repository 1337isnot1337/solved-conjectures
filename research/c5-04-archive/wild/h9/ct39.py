from covh import *
import clarabel as cb
from scipy import sparse
from itertools import combinations
N=39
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
@cache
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
class System:
 def __init__(self,D):
  self.eye=np.eye(D+1);self.one=self.eye[0];self.d=1
  self.eq=[];self.ge=[];self.psd=[]
  self.names=[];self.aux={}
 def mat(self,n,name):
  a=np.zeros((n,n,len(self.one)))
  for i in range(n):
   for j in range(i+1):a[i,j]=a[j,i]=self.var((*name,i,j))
  return a
 def var(self,name):
  self.names.append(name);self.d+=1
  return self.eye[self.d-1]
 def optimize(self,tar,verbose=False):
  a=[];cones=[];labels=[]
  if self.eq:a.extend(self.eq);cones.append(cb.ZeroConeT(len(self.eq)))
  if self.ge:a.extend(self.ge);cones.append(cb.NonnegativeConeT(len(self.ge)))
  for name,Q in self.psd:
   n=len(Q)
   cones.append(cb.PSDTriangleConeT(n))
   labels.append((name,n,len(a)))
   for i in range(n):
    for j in range(i+1):a.append(Q[j,i]*(1 if i==j else sqrt(2)))
  W=np.array(a)[:,:self.d]
  P=sparse.csc_matrix((self.d-1,self.d-1));cfg=cb.DefaultSettings()
  cfg.verbose=verbose;cfg.max_threads=1;cfg.tol_gap_abs=1e-8;cfg.tol_feas=1e-8
  sol=cb.DefaultSolver(P,-tar[1:self.d],sparse.csc_matrix(-W[:,1:]),W[:,0],cones,cfg).solve()
  self.z=np.array(sol.z);self.dual={};self.sol=sol;self.primal=np.zeros(len(self.one));self.primal[:self.d]=np.r_[1.,sol.x]
  for name,n,b in labels:
   r=np.zeros((n,n))
   for i in range(n):
    for j in range(i+1):r[i,j]=r[j,i]=sol.z[b]/(1 if i==j else sqrt(2));b+=1
   self.dual[name]=r
  return -sol.obj_val
@cache
def calc(n,h):
 types,g,m,C,M=compute(n,h)
 u=types.index((4,)+(2,)*8)
 v=types.index((2,)*10)
 return types+[('mix',)],g,m,np.concatenate((C,((1-RHO)*C[u]+RHO*C[v])[None])),{p:np.r_[d,(1-RHO)*d[u]+RHO*d[v]]for p,d in M.items()}

class Pass:
 def __init__(self,h,sy,typ,n=39,reg=True,detail=True):
  self.h=h;self.sy=sy
  types,g,mu,C,M=calc(n,h)
  i=types.index(typ)
  t=(n-h)//3
  a=jj(h)
  v=np.array([[int(k==j) for k,l in g]for j in a])
  m=v@mu;c=v@C[i]@v.T
  corr=C[i,:t,:t]+np.outer(mu[:t],mu[:t])
  cross=np.vstack([mu[:t],v@C[i,:,:t]+np.outer(m,mu[:t])])
  raw=np.zeros((1+len(m),1+len(m)))
  raw[1:,1:]=c;raw+=np.outer(np.r_[1,m],np.r_[1,m])
  self.anchor=cross@np.linalg.inv(corr) if reg else np.zeros_like(cross)
  self.total=raw-cross@np.linalg.solve(corr,cross.T) if reg else raw
  self.extra=[b for b in a if b==3];self.H={};self.idx={};self.blocks={};self.full={}
  for r in range(h//2+1):
   s=sub(h,r)
   if not s:continue
   z=[(b,x)for x in 'BU' for b in s]+[(b,'J')for b in s if b in self.extra]
   if r==0:z=[(0,'P')]+z
   self.idx[r]={v:u for u,v in enumerate(z)}
   self.H[r]=sy.mat(len(z),(h,r))
   sy.psd.append(((h,r,'inside'),self.H[r]))
   A=[i for i in range(len(z))if z[i][1] in 'PU']
   x=self.H[r][A,:][:,A]
   self.blocks[r]=x
   if r==0:K=self.total
   else:K=np.array([[trans(h,u,w)[1][r]@np.array([M[min(u,w),max(u,w),l][i]for l in range(min(u,w)+1)]) for w in s]for u in s])
   self.full[r]=K
   sy.psd.append(((h,r,'outside'),K[:,:,None]*sy.one-x))
  self.p=self.H[0][0,0]
  for b in a:
   u=self.m(b,'U');bb=self.m(b,'B')
   sy.ge.extend((self.p-bb,bb,u-bb))
   sy.eq.extend((self.x(b,b,b,'B','B')-bb,self.x(b,b,b,'U','B')-u))
   sy.ge.append(n*(u-bb)-self.x(b,b,b)+u)
   if b in self.extra:
    zj=self.m(b,'J')
    sy.eq.extend((self.x(b,b,b,'J','J')-zj,self.x(b,b,b,'J','B')-zj))
    sy.ge.extend((zj,bb-zj,u-bb-zj,self.x(b,b,b,'U','J')-2*zj))
   z=M[b,b,b][i]-m[a.index(b)]
   sy.aux[len(sy.ge)]=M[b,b,b]-m[a.index(b)]
   sy.ge.append(z*sy.one-self.x(b,b,b)+u)
   for d in a:
    for l in range(0,min(b,d)+1):
     if 2*d==h and 2*l>b:continue
     if 2*b==h and 2*l>d:continue
     bb0=self.x(b,d,l,'B','B')
     ub=self.x(b,d,l,'U','B')
     uu=self.x(b,d,l)
     bu=self.x(b,d,l,'B','U')
     if b in self.extra:
      zj=self.m(b,'J')
      jb=self.x(b,d,l,'J','B')
      ju=self.x(b,d,l,'J','U')
      sy.ge.extend((jb,zj-jb,bb0-jb,bb-zj-bb0+jb,ub-bb0-jb,u-bb-zj-ub+bb0+jb))
      if d in self.extra:
       bj=self.x(b,d,l,'B','J')
       uj=self.x(b,d,l,'U','J')
       zz=self.x(b,d,l,'J','J')
       sy.ge.extend((zz,jb-zz,bb0-jb-bj+zz,ju-jb-zz,bu-bb0-bj-ju+jb+zz,uu-ub-bu+bb0-ju-uj+bj+jb+zz))
     if detail:
      sy.ge.extend((bb0,bb-bb0,bb0-bb-self.m(d,'B')+self.p,ub-bb0,
             u-bb-ub+bb0,uu-ub-bu+bb0))
      if b<=d:sy.aux[len(sy.ge)]=M[b,d,l];sy.ge.append(M[b,d,l][i]*sy.one-uu)
  if h==6:
   sy.eq.append(self.m(3,'B')-self.p+sy.success)
  if h==9:
   f=self.x(3,3,0,'B','B');m0=self.m(3,'B')
   sy.ge.extend((3*m0-2*f-self.p+sy.success,self.p-3*m0+3*f,3*f-6*m0+3*self.p))
   wt=np.array([sy.var(('wt',k))for k in range(28,85)])
   sy.ge.extend(wt);self.dist=wt
   fr=np.arange(28,85)/84
   sy.eq.extend((wt.sum(axis=0)-self.p,fr@wt-m0,(fr*fr)@wt-self.H[0][1,1]))
   sy.ge.append(self.H[1][0,0]-np.array(anchors())@wt[:15])
   e=np.arange(28,85);M2=np.maximum(9*e-216,np.maximum(150,(420-3*e)/2))
   M2[:12]=168
   sy.ge.append(756*self.x(3,3,2,'B','B')-M2@wt)
  self.vars=a
 def m(self,a,k='U'):return self.H[0][0,self.idx[0][a,k]]
 @cache
 def x(self,b,d,l,p='U',q='U'):
  coeff=trans(self.h,b,d)[0][l]
  return sum(y*self.H[r][self.idx[r][b,p],self.idx[r][d,q]]for r,y in enumerate(coeff) if r in self.idx and (b,p)in self.idx[r]and(d,q)in self.idx[r])
 def project(self,child,detail=True):
  h=self.h;sy=self.sy
  sy.eq.append(self.p-self.m(3,'B')-child.p)
  def cond(a,b,l):
   return sum(self.x(*augment(h,a,b,l,x,y))for x in (0,1)for y in (0,1))
  def avg(a):
   return sum(self.m(arm(h,a,x)[0])for x in (0,1))
  def bad(a):
   return sum(self.x(3,*arm(h,a,x),'B','U')for x in (0,1))
  for a in child.vars:
   sy.eq.append(child.m(a)-avg(a)+bad(a))
   for b in child.vars:
    if b<a:continue
    for l in range(a+1):
     if detail:sy.ge.append(cond(a,b,l)-child.x(a,b,l))
  # full binary distribution for T,A,A+T, inclusion-exclusion
  for a in child.vars:
   b,g=arm(h,a,1)
   u,v,w=self.m(3,'B'),self.m(a,'B'),self.m(b,'B')
   uv=self.x(3,a,0,'B','B');uw=self.x(3,b,g,'B','B')
   vw=self.x(a,b,a if a+3==b else 0,'B','B')
   zero=child.p-child.m(a,'B')
   triple=self.p-zero-u-v-w+uv+uw+vw
   sy.ge.extend((triple,uv-triple,uw-triple,vw-triple,u-uv-uw+triple,v-uv-vw+triple,w-uw-vw+triple))
   if a in child.extra:
    z=child.m(a,'J')
    sy.eq.append(vw-triple-z)
  def con(a,b,l,p,q):
   return sum(self.x(*augment(h,a,b,l,x,y),p,q)for x in (0,1)for y in (0,1))
  def proj(r,u,w):
   a,p=u;b,q=w
   if not a or not b:
    if not a and not b:return self.p
    if not a:a,p=b,q
    return sum(self.m(arm(h,a,x)[0],p)for x in (0,1))
   return sum(f*con(a,b,l,p,q) for l,f in enumerate(trans(h-3,a,b)[1][r]))
  def ch(r,u,w):
   a,p=u;b,q=w
   tab=child.idx[r]
   return sum(child.H[r][tab[a,x],tab[b,y]]for x in ('BJ' if p=='B' else p) for y in ('BJ' if q=='B' else q))
  for r,mat in child.blocks.items():
   v=sub(h-3,r)
   keys=([(0,'P')]if not r else [])+[(b,'U')for b in v]+[(b,'B')for b in v if b in child.extra]
   z=[[proj(r,u,w)-ch(r,u,w)for w in keys]for u in keys]
   if not r:
    def middle(b,p):
     if not b:return self.m(3)
     return sum(self.x(3,*arm(h,b,y),'U',p)for y in (0,1))
    v=[middle(a,p) for a,p in keys]
    for ii,(a,p) in enumerate(keys):
     sy.ge.append(v[ii]-z[0][ii])
    z=[row+[e]for row,e in zip(z,v)]+[v+[self.x(3,3,3)]]
   sy.psd.append(((h,r,'edge'),np.array(z)))
def probe(m=741,H=39):
 global RHO
 RHO=1.5*(741-m)/741;calc.cache_clear()
 sy=System(2800 if H==36 else 2040 if H==33 else 1650);sy.success=sy.var(('success',));groups={}
 for h in range(6,H+1,3):
  x=Pass(h,sy,('mix',),39);groups[h]=x
  if h>6:x.project(groups[h-3])
  if h==36:sy.eq.append(x.p-(1-m/comb(39,3))*sy.one)
  if h==39:
   sy.eq.append(x.p-sy.one)
   sy.eq.append(x.m(3,'B')-m/comb(39,3)*sy.one)
 print('dimensions',sy.d,len(sy.eq),len(sy.ge),flush=True)
 obj=sy.optimize(-sy.success)
 print('result',m,H,obj,sy.sol.status,flush=True)
 for h,x in groups.items():
  q=x.p@sy.primal
  means=np.array([(x.m(a,'B')@sy.primal/q,x.m(a)@sy.primal/q,x.x(a,a,a)@sy.primal/q) for a in x.vars])
  print('h',h,'p',round(q,6),'b,u,u2',np.round(means,5).tolist())
  if h==9:print('harmonics B9',np.round([H[0 if i else 1,0 if i else 1]@sy.primal/q*84 for i,H in x.H.items()],4))
 Pass.x.cache_clear()
if __name__=='__main__':probe(*map(int,sys.argv[1:]))

