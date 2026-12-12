from covh import *
import clarabel as cb
from scipy import sparse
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
 u=types.index((3,)+(2,)*10)
 v=types.index((2,)+(2,)*9+(3,))
 return types+[('mix',)],g,m,np.concatenate((C,((1-RHO)*C[u]+RHO*C[v])[None])),{p:np.r_[d,(1-RHO)*d[u]+RHO*d[v]]for p,d in M.items()}

class Pass:
 def __init__(self,h,sy,typ,n=45,reg=True,detail=True):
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
  self.H={};self.idx={};self.blocks={};self.full={}
  for r in range(h//2+1):
   s=sub(h,r)
   if not s:continue
   z=[(b,x)for x in 'BU' for b in s]
   if r==0:z=[(0,'P')]+z
   self.idx[r]={v:u for u,v in enumerate(z)}
   self.H[r]=sy.mat(len(z),(h,r))
   sy.psd.append(((h,r,'inside'),self.H[r]))
   A=[i for i in range(len(z))if z[i][1]!='B']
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
     if detail:
      sy.ge.extend((bb0,bb-bb0,bb0-bb-self.m(d,'B')+self.p,ub-bb0,
             u-bb-ub+bb0,uu-ub-bu+bb0))
      if b<=d:sy.aux[len(sy.ge)]=M[b,d,l];sy.ge.append(M[b,d,l][i]*sy.one-uu)
  if h==6:sy.eq.append(self.m(3,'B')-self.p)
  if h==9:
   f=self.x(3,3,0,'B','B');m0=self.m(3,'B')
   sy.ge.extend((3*m0-2*f-self.p,self.p-3*m0+3*f,3*f-6*m0+3*self.p))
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
  for r,mat in child.blocks.items():
   v=sub(h-3,r)
   def el(a,b):
    return sum(f*cond(a,b,l)for l,f in enumerate(trans(h-3,a,b)[1][r]))
   z=[[el(a,b)for b in v]for a in v]
   if not r:
    z=[[self.p]+[avg(b)for b in v]]+[[avg(a)]+row for a,row in zip(v,z)]
   sy.psd.append(((h,r,'edge'),np.array(z)-mat))
def go(typ,H=15,n=45,reg=True,detail=True,show=False,bounds=None):
 p0=bounds or {6:.0677,9:.1492,12:.2149,15:.2792,18:.345,21:.413,24:.4835,27:.556,30:.630}
 sy=System(1300 if H>=24 else 925)
 groups={};t=sy.var(('t',));tp=[]
 for h in range(6,H+1,3):
  x=Pass(h,sy,typ,n,reg,detail);groups[h]=x
  if h>6:x.project(groups[h-3],detail)
  if h==H:tp.append(len(sy.ge));sy.ge.append(x.p-t)
 v=sy.optimize(t)
 print('result',typ[:3],H,reg,detail,round(v,6),sy.sol.status,'p-weights',np.round(sy.z[np.array(tp)+len(sy.eq)],3),flush=True)
 if show:
  for h,x in groups.items():
   print('h',h,'p',round(x.p@sy.primal,6), 'b,u',np.round([(x.m(a,'B')@sy.primal/(x.p@sy.primal),x.m(a)@sy.primal/(x.p@sy.primal))for a in x.vars],4).tolist())
   if h==9:print('dist',[(j+28,round(float(u/(x.p@sy.primal)),4))for j,u in enumerate(x.dist@sy.primal)if u>1e-6])
 return v,sy,groups

def evaldual(typ,H,n=45,reg=True,detail=True,show=False):
 val,sy,groups=go(typ,H,n,reg,detail)
 types=calc(n,H)[0]
 score=np.zeros(len(types))
 pr=np.zeros_like(score)
 for k,data in sy.aux.items():pr+=sy.z[len(sy.eq)+k]*data
 score+=pr
 j0=types.index(typ)
 if show:print('aux',pr[j0],float(pr.max()))
 for h,o in groups.items():
  T,g,mu,C,M=calc(n,h);assert T==types
  v=np.array([[int(k==j)for k,l in g]for j in jj(h)])
  t=(n-h)//3
  F=np.vstack([np.zeros(len(g)),v])
  F[:,:t]-=o.anchor
  m=F@mu;m[0]+=1
  K=(F@C@F.T)+np.outer(m,m)
  vals=[]
  for r in o.blocks.keys():
   if r:
    s=sub(h,r)
    K=np.stack([np.stack([trans(h,u,w)[1][r]@np.array([M[min(u,w),max(u,w),l]for l in range(min(u,w)+1)])for w in s],axis=-1)for u in s],axis=-2)
   Y=sy.dual[h,r,'outside']
   d=np.sum(K*Y,axis=(1,2))
   vals.append((r,round(d[j0],6),round(float(abs(Y).max()),6)))
   score+=d
  if show:print(h,vals)
 print('cost at test',round(score[j0],7),'error',score[j0]-val)
 for root in [False,True]:
  j=max((j for j,q in enumerate(types)if q[0]!='mix' and (q[0]==2)==root),key=lambda i:score[i])
  print('worst',root,types[j],score[j],flush=True)
 Pass.x.cache_clear()
 return val,score,sy,groups

def mixed(h,rho):
 global RHO
 RHO=rho
 calc.cache_clear()
 val,score,sy,groups=evaldual(('mix',),h,show=False)
 tp=calc(45,h)[0][:-1]
 b,a=[max(cost for x,cost in zip(tp,score)if (x[0]==2)==r)for r in (True,False)]
 limits=np.loadtxt(f'../h7/l45_{h}.tsv')
 m,p=limits.T
 gap=p/1e12-a-(b-a)*(990-m)*1.5/990
 print('mix',h,rho,'range',a,b,'min',float(min(gap)),'at',int(m[np.argmin(gap)]),'sig',sy.d,'eq',len(sy.eq),'ge',len(sy.ge),flush=True)
 return sy

def rho(h,a,k):
 return comb(h-a,k)/comb(a,k)/comb(h-k,k)
def export(sy,groups,H):
 import gzip,json
 den=10**11
 def pack(Q):
  V,P=np.linalg.eigh((Q+Q.T)/2)
  X=((P*np.sqrt(np.maximum(0,V))).T)
  return [[round(float(y)*den)for y in x] for x in X if np.max(abs(x)*den)>.49]
 eq=[round(float(x)*den)for x in sy.z[:len(sy.eq)]]
 ge=[max(0,round(float(x)*den))for x in sy.z[len(sy.eq):len(sy.eq)+len(sy.ge)-1]]
 psd=[]
 for (h,r,kind),Q in sy.dual.items():
  k=h-3 if kind=='edge'else h
  s=sub(k,r)
  columns=([0]if not r else [])+s*(2 if kind=='inside' else 1)
  D=np.array([1/sqrt(rho(k,a,r))for a in columns])
  Q=Q*D[:,None]*D[None,:]
  if r==0 and kind=='outside':
   G=np.hstack([np.eye(len(Q)),-groups[h].anchor])
   Q=G.T@Q@G
  psd.append([h,r,kind,pack(Q)])
 doc={'scale':den,'equal':eq,'upper':ge,'squares':psd}
 print('dims',len(eq),len(ge),len(psd),max(map(abs,eq)),max(ge))
 with open(f'prices{H}.json.gz','wb')as fd:fd.write(gzip.compress(json.dumps(doc,separators=(',',':')).encode(),mtime=0))
 return doc
if __name__=='__main__':
 RHO=.22
 h=24
 val,score,sy,groups=evaldual(('mix',),h,show=True)
 export(sy,groups,h)

