from covh import *
from nocat import trans, jj, anchors
from spsys import System
from tribank import adjust
from functools import cache
from itertools import product,combinations
def mask(n,a,j,kind):
 if kind=='U' or kind=='C':return 1.
 if kind=='D':return 1. if a+3*j<=n//2 else -1.
 if kind=='E':return float(j==0)
 if kind=='F':return float(j==(n-H)//3)
 if kind=='R':return (-1.)**(a+j)
 raise ValueError(kind)

@cache
def common(n,h,typ):
 types,g,mu,C,M=compute(n,h)
 if typ[0]=='mix':
  _,u,v,p=typ
  return g,mu,(1-p)*C[types.index(u)]+p*C[types.index(v)],{x:(1-p)*y[types.index(u)]+p*y[types.index(v)]for x,y in M.items()}
 i=types.index(typ)
 return g,mu,C[i],{x:y[i]for x,y in M.items()}

@cache
def atomcell(n,h,typ,a,b,l):
 assert a<=b
 tp,R=kernels(n)
 if typ[0]=='mix':
  _,u,v,p=typ
  i=tp.index(u);j=tp.index(v)
  def get(key):return (1-p)*R[key][i]+p*R[key][j] if key in R else 0.
 else:
  i=tp.index(typ)
  def get(key):return R[key][i] if key in R else 0.
 t=(n-h)//3
 v=np.zeros((t+1,t+1))
 for k,((r,s),coeff,u)in cells(n,h,a,b,l).items():
  v[r,s]+=n*coeff*((n-1)*get(k)+u)
 return v

@cache
def outs(n,h,typ,a,b,p,q):
 if a>b:return outs(n,h,typ,b,a,q,p)
 if p==q=='U':
  M=common(n,h,typ)[3];v=np.array([M[a,b,i]for i in range(a+1)])
 else:
  t=(n-h)//3
  ps=np.array([mask(n,a,i,p)for i in range(t+1)])
  qs=np.array([mask(n,b,i,q)for i in range(t+1)])
  v=np.array([ps@atomcell(n,h,typ,a,b,l)@qs for l in range(a+1)])
 return trans(h,a,b)[1]@v
def orbit_constraints(L,sy):
 from itertools import combinations_with_replacement
 h=L.h;q=h//3
 def hit_terms(r):
  tally=defaultdict(float)
  for j in range(1,q//2+1):
   for t in combinations(r,j):
    tally[3*j,sum(t)]+=.5 if 2*j==q else 1.
  return tally
 def opts(a):
  if a in L.z and L.kind=='E':return ['B','U','E']
  return ['B','U']
 for a in L.v:
  if a in L.z and L.kind=='E':
   err=(L.x(a,a,a,'E','E')-L.mean(a,'E'))*.5
   for b in L.v:
    for l in range(min(a,b)+1):
     eb=L.x(a,b,l,'E','B');bb=L.x(a,b,l,'B','B')
     eu=L.x(a,b,l,'E','U');bu=L.x(a,b,l,'B','U')
     ua=L.mean(a,'U');ea=L.mean(a,'E');ba=L.mean(a,'B')
     sy.ge.extend((bb-eb+err,ba-ea-bb+eb+err,bu-bb-eu+eb+(L.n-1)*err))
     if b in L.z:
      be=L.x(a,b,l,'B','E');ee=L.x(a,b,l,'E','E')
      err2=(L.x(b,b,b,'E','E')-L.mean(b,'E'))*.5
      sy.ge.extend((eb-ee+3*err2,bb-eb-be+ee+err+err2))
  if q<3 or q//2*3>max(L.v):continue
  for r in combinations_with_replacement(range(4),q):
   if sum(r)!=a:continue
   terms=hit_terms(r)
   def slack(p):
    return sum(c*(L.x(a,b,l,p,'B') if p!='P'else L.mean(b,'B'))for (b,l),c in terms.items())-(L.mean(a,p)if p!='P'else L.p)
   v={p:slack(p)for p in opts(a)+['P']}
   sy.ge.extend((v['B'],v['U']-v['B'],v['P']-v['B']))
   if 'E'in v:
    sy.ge.extend((v['E'],v['B']-v['E']+(2**(q-1)-2)*err,v['U']-v['E']))

class Level:
 def __init__(self,n,h,typ,sy,cap=9,kind='D',mark_max=9,usecat=False):
  self.n=n;self.h=h;self.sy=sy;self.kind=kind
  self.v=[a for a in jj(h)if a<=cap];V=self.v
  if kind=='D':
   self.z=[a for a in V if a+n-h>n//2 and a<=mark_max]
  elif kind!='':self.z=[a for a in V if a<=mark_max]
  else:self.z=[]
  self.idx={};self.H={};self.obs={}
  g,mu,C,M=common(n,h,typ)
  t=(n-h)//3
  parity=lambda a,p,r: a*2!=h or p=='E' or r%2==int(p in ('D','R'))
  for r in range(max(V)+1):
   keys=([(0,'P')]if not r else [])+[(a,p)for p in ('B','U',kind)for a in (self.z if p==kind else V)if a>=r and parity(a,p,r)]
   if not keys:continue
   self.idx[r]=dict(zip(keys,range(len(keys))))
   mat=sy.mat(len(keys),(h,r))
   self.H[r]=mat
   sy.psd.append(((h,r,'in'),mat))
   raw=[k for k in keys if k[1]!='B']
   indices=[self.idx[r][k]for k in raw]
   x=mat[indices][:,indices]
   if r:
    K=np.array([[outs(n,h,typ,a,b,p,q)[r]for b,q in raw]for a,p in raw])
   else:
    A=np.array([[mask(n,a,j,p) if a==b else 0. for b,j in g]for a,p in raw if a])
    means=A@mu
    F=np.vstack([np.zeros(len(g)),A])
    w=np.r_[1.,means]
    G=F@C[:,:t]+np.outer(w,mu[:t])
    K=F@C@F.T+np.outer(w,w)
    K-=G@np.linalg.solve(C[:t,:t]+np.outer(mu[:t],mu[:t]),G.T)
   if r<=9:K=adjust(n,h,typ,raw,r,K,common,False)
   self.obs[r]=raw
   sy.psd.append(((h,r,'out'),K[:,:,None]*sy.one-x))
  self.p=self.H[0][0,0]
  self.zero=sy.one*0
  for a in V:
   U=self.mean(a,'U');B=self.mean(a,'B')
   sy.ge.extend((B,U-B,self.p-B))
   sy.eq.extend((self.x(a,a,a,'B','B')-B,self.x(a,a,a,'U','B')-U))
   sy.ge.append((M[a,a,a]-sum(u for (b,j),u in zip(g,mu)if a==b))*sy.one-self.x(a,a,a,'U','U')+U)
   sy.ge.append(n*(U-B)-self.x(a,a,a,'U','U')+U)
   if kind=='E' and a in self.z:
    E=self.mean(a,kind)
    sy.ge.extend((E,3*B-E,U-E))
    sy.eq.append(self.x(a,a,a,'B',kind)-E)
    ee=self.x(a,a,a,kind,kind)
    eu=self.x(a,a,a,kind,'U')
    uu=self.x(a,a,a,'U','U')
    Etotal=sum(u for (b,j),u in zip(g,mu)if a==b and j==0)
    K=atomcell(n,h,typ,a,a,a)[0,0]
    sy.ge.extend((ee-E,3*E-ee,eu-ee,uu+ee-2*eu-U+E,(K-Etotal)*sy.one-ee+E,Etotal*sy.one-E))
    if a*2==h:
     sy.ge.extend((U-2*E,uu+2*ee+2*self.x(a,a,0,kind,kind)-4*eu-U+2*E))
   elif a in self.z:
    D=self.mean(a,kind)
    sy.ge.extend((U+D,U-D))
    sy.eq.append(self.x(a,a,a,'B',kind)-D)
    dd=self.x(a,a,a,kind,kind)
    du=self.x(a,a,a,kind,'U')
    uu=self.x(a,a,a,'U','U')
    sy.ge.extend((uu-dd,uu+dd+2*du-2*(U+D),uu+dd-2*du-2*(U-D)))
   for b in V:
    for l in range(min(a,b)+1):
     if False:continue
     bb=self.x(a,b,l,'B','B');ub=self.x(a,b,l,'U','B');bu=self.x(a,b,l,'B','U');uu=self.x(a,b,l,'U','U')
     sy.ge.extend((bb,B-bb,bb-B-self.mean(b,'B')+self.p,ub-bb,U-B-ub+bb,uu-ub-bu+bb))
     if a<=b:sy.ge.append(M[a,b,l]*sy.one-uu)
     if a in self.z and kind=='E':
      eb=self.x(a,b,l,'E','B');eu=self.x(a,b,l,'E','U');ee=self.x(a,a,a,'E','E');ea=self.mean(a,'E')
      sy.ge.extend((eb,ea-eb,ub-eb,U-ea-ub+eb,eu-eb,uu-ub-eu+eb,3*bb-eb,3*(B-bb)-ea+eb,3*(bu-bb)-eu+eb))
      if b in self.z:
       ez=self.x(a,b,l,'E','E');be=self.x(a,b,l,'B','E');ue=self.x(a,b,l,'U','E')
       sy.ge.extend((ez,eu-ez,uu-ue-eu+ez,3*eb-ez,3*ub-ue-3*eb+ez))
       if h==6:
        alt=3-l
        f=self.x(a,b,alt,'E','E')
        sy.ge.extend((ub-2*eb,uu-2*eu,ue-ez-f,uu-4*eu+2*ez+2*f))
     elif a in self.z:
      db=self.x(a,b,l,kind,'B');du=self.x(a,b,l,kind,'U')
      sy.ge.extend((ub-db,ub+db,U-D-ub+db,U+D-ub-db,uu-ub+du-db,uu-ub-du+db))
     if kind!='E' and a in self.z and b in self.z and a<=b:
      ud=self.x(a,b,l,'U',kind);dd=self.x(a,b,l,kind,kind)
      sy.ge.extend((uu+ud+du+dd,uu+ud-du-dd,uu-ud+du-dd,uu-ud-du+dd))
  orbit_constraints(self,sy)
  if h==6:sy.eq.append(self.mean(3,'B')-self.p)
  if h==9:
   f=self.x(3,3,0,'B','B');m0=self.mean(3,'B')
   sy.ge.extend((3*m0-2*f-self.p,self.p-3*m0+3*f,3*f-6*m0+3*self.p))
   if usecat:
    wt=np.array([sy.var(('wt',k))for k in range(28,85)])
    sy.ge.extend(wt);self.dist=wt
    fr=np.arange(28,85)/84
    sy.eq.extend((wt.sum(axis=0)-self.p,fr@wt-m0,(fr*fr)@wt-self.H[0][1,1]))
    sy.ge.append(self.H[1][0,0]-np.array(anchors())@wt[:15])
    e=np.arange(28,85);M2=np.maximum(9*e-216,np.maximum(150,(420-3*e)/2))
    M2[:12]=168
    sy.ge.append(756*self.x(3,3,2,'B','B')-M2@wt)

 def mean(self,a,p):
  return self.H[0][0,self.idx[0][a,p]] if (a,p)in self.idx[0] else self.zero
 @cache
 def x(self,a,b,l,p,q):
  return sum((v*self.H[r][self.idx[r][a,p],self.idx[r][b,q]]for r,v in enumerate(trans(self.h,a,b)[0][l])if r in self.idx and (a,p)in self.idx[r] and (b,q)in self.idx[r]),self.zero)
 def arm(self,a,p,x):
  s=a+3*x;sgn=1;i=3*x
  if s*2>self.h:s,i=self.h-s,3-i;sgn=-1 if p in ('D','R') else 1
  if p=='D' and s+self.n-self.h<=self.n//2:p='U'
  return s,p,sgn,i
 def link(self,y):
  h=self.h;sy=self.sy
  def eligible(a,p):
   if a==0:return True
   for x in ((0,)if p=='E'else (0,1)):
    s,t,_,_=self.arm(a,p,x)
    if s not in self.v or (t not in ('U','B') and s not in self.z):return False
   return True
  @cache
  def avg(a,p,k):
   ans=self.zero
   for x in ((0,)if p=='E'else (0,1)):
    s,d,m,i=self.arm(a,p,x)
    ans=ans+m*(self.mean(s,d) if k=='P'else self.x(3,s,i,k,d))
   return ans
  @cache
  def joint(a,b,l,p,q):
   u=self.zero
   for x,z in product(((0,)if p=='E'else(0,1)),((0,)if q=='E'else(0,1))):
    s,k,d,_=self.arm(a,p,x)
    t,g,e,_=self.arm(b,q,z)
    i=l+3*x*z
    if s!=a+3*x:i=b+3*z-i
    if t!=b+3*z:i=s-i
    u=u+d*e*self.x(s,t,i,k,g)
   return u
  b3=self.mean(3,'B')
  sy.eq.append(self.p-b3-y.p)
  for a in y.v:
   if not eligible(a,'U'):continue
   for d in ('U',self.kind):
    if d!='U' and (a not in y.z or not eligible(a,d) or 2*a==y.h and d!='E'):continue
    sy.eq.append(y.mean(a,d)-avg(a,d,'P')+avg(a,d,'B'))
   for b in y.v:
    if b<a or not eligible(b,'U'):continue
    for l in range(a+1):
     uu=joint(a,b,l,'U','U')-y.x(a,b,l,'U','U')
     sy.ge.append(uu)
     if a in y.z and b in y.z and eligible(a,self.kind)and eligible(b,self.kind):
      d=self.kind
      ud=joint(a,b,l,'U',d)-y.x(a,b,l,'U',d)
      du=joint(a,b,l,d,'U')-y.x(a,b,l,d,'U')
      dd=joint(a,b,l,d,d)-y.x(a,b,l,d,d)
      if d=='E':
       sy.ge.extend((dd,ud-dd,du-dd,uu-du-ud+dd))
      else:sy.ge.extend((uu+ud+du+dd,uu+ud-du-dd,uu-ud+du-dd,uu-ud-du+dd))
   b,_,_,k=self.arm(a,'B',1)
   u,v,w=b3,self.mean(a,'B'),self.mean(b,'B')
   uv=self.x(3,a,0,'B','B');uw=self.x(3,b,k,'B','B');vw=self.x(a,b,a if b==a+3 else 0,'B','B')
   all0=y.p-y.mean(a,'B');all1=self.p-all0-u-v-w+uv+uw+vw
   sy.ge.extend((all1,uv-all1,uw-all1,vw-all1,u-uv-uw+all1,v-uv-vw+all1,w-uw-vw+all1))
  for r,keys in y.obs.items():
   ks=[k for k in keys if eligible(*k)]
   if not ks:continue
   def entry(a,p,b,q):
    if a and b:return sum(w*joint(a,b,l,p,q)for l,w in enumerate(trans(y.h,a,b)[1][r]))
    if a:return avg(a,p,'P')
    if b:return avg(b,q,'P')
    return self.p
   Z=[[entry(a,p,b,q)-y.H[r][y.idx[r][a,p],y.idx[r][b,q]]for b,q in ks]for a,p in ks]
   if not r:
    v=[avg(a,p,'U') if a else self.mean(3,'U')for a,p in ks]
    Z=[row+[z]for row,z in zip(Z,v)]+[v+[self.x(3,3,3,'U','U')]]
   sy.psd.append(((h,r,'link'),np.array(Z)))
def trial(n,H,typ,cap=9,kind='D',mark_max=9,usecat=True):
 sy=System(4030 if cap==9 and kind else 1200)
 p={}
 for h in range(6,H+1,3):
  x=Level(n,h,typ,sy,cap,kind,mark_max,usecat)
  from m2lib import newM,connectM,armM
  if h<=24:newM(x,typ)
  if h==9:
   from Mstar import bandsJ
   bandsJ(x,typ,common,atomcell)
   from pa9 import inside9
   inside9(x,typ)
  if h>6:
   x.link(p[h-3])
   from armsM import armPSD
   armPSD(x,p[h-3])
   if h<=24:
    armM(x,p[h-3]);connectM(x,p[h-3])
  p[h]=x

 from armband import arm_bands
 arm_bands(p[9])
 from lev3 import add
 for h,types in [(9,'BEU'),(12,'BEU'),(15,'B'),(18,'B')]:
  add(p[h],p[h-3],types=types,orbits=h<=12)
 print('dims',sy.d,len(sy.eq),len(sy.ge),flush=True)
 sy.eq.append(x.p-34/37*sy.one)
 mode=int(__import__('sys').argv[1])
 y=p[9]; U=y.idx[1][3,'U']
 goal=[-y.dist[:6].sum(axis=0),-y.H[1][U,U],-y.H[1][0,0],-y.dist[:12].sum(axis=0),y.mean(3,'B')/0.4-y.p, p[6].p,-y.dist[0],-sum(w*max(0,1-i/6)for i,w in enumerate(y.dist))][mode]
 if mode==7:
  _,R,V,I=y.byband[0]; W=R[0][0];K=R[0][4]+R[1][4]
  ka,j,mid=84*np.array(V[:3])@(W-K)
  hx,jx,mm=84*np.array(V[:3])@K
  score=W[0]-.22*(ka+j)+.05*(hx-4*W[0])+.015*(jx-9*W[0])
  goal=-score
 val=sy.optimize(goal)
 print('mode',mode,'star',sum(y.dist[:6])@sy.primal,'N',y.p@sy.primal,'H1',y.H[1][U,U]@sy.primal,'B1',y.H[1][0,0]@sy.primal,'counts',[(28+i,round(float(v),4))for i,v in enumerate(y.dist@sy.primal)if v>1e-3],flush=True)
 for a,H,G,I in y.byband:
  mass=H[0][0,0]@sy.primal
  print('band',a,round(mass,5),'means',np.round([84*u@H[0][0]@sy.primal/mass for u in G+[I[-1]]],4))
  if a==28:
   print('center',np.round([84*u@(H[0][4]+H[1][4])@sy.primal/mass for u in G+[I[-1]]],4))
 print('maximum',n,max(p),typ,cap,kind,usecat,val,sy.sol.status,flush=True)
 print('p',[(k,round(float(z.p@sy.primal),5))for k,z in p.items()])
 Level.x.cache_clear()
 return val,sy,p
if __name__=='__main__':
 n=39;typ=(4,)+(2,)*8
 trial(n,36,typ,9,'E',3)

