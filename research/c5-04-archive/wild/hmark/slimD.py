from covh import *
from nocat import trans, jj, anchors
from spsys import System
from itertools import product,combinations
from mKernel import *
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
   K=zker(h,typ,raw,r,n)
   self.obs[r]=raw
   sy.psd.append(((h,r,'out'),K@sy.mix-x))
  self.p=self.H[0][0,0]
  self.zero=sy.one*0
  for a in V:
   U=self.mean(a,'U');B=self.mean(a,'B')
   sy.ge.extend((B,U-B,self.p-B))
   sy.eq.extend((self.x(a,a,a,'B','B')-B,self.x(a,a,a,'U','B')-U))
   sy.ge.append((M[a,a,a]-sum(u for (b,j),u in zip(g,mu)if a==b))@sy.mix-self.x(a,a,a,'U','U')+U)
   sy.ge.append(n*(U-B)-self.x(a,a,a,'U','U')+U)
   if kind=='E' and a in self.z:
    E=self.mean(a,kind)
    sy.ge.extend((E,3*B-E,U-E))
    sy.eq.append(self.x(a,a,a,'B',kind)-E)
    ee=self.x(a,a,a,kind,kind)
    eu=self.x(a,a,a,kind,'U')
    uu=self.x(a,a,a,'U','U')
    Etotal=sum(u for (b,j),u in zip(g,mu)if a==b and j==0)
    K=atom(n,h,typ,a,a,a)[:,0,0]
    sy.ge.extend((ee-E,3*E-ee,eu-ee,uu+ee-2*eu-U+E,(K-Etotal)@sy.mix-ee+E,Etotal*sy.one-E))
    ec=2 if a*2==h else 1
    sy.ge.extend((3*(U-B)-ec*(ee-E),uu-U-ec*(ee-E),uu-U-2*(U-B),(U-B)*3+ee-eu))
    if a*2==h:
     sy.ge.extend((U-2*E,3*(U-B)-2*(ee-E)-self.x(a,a,0,kind,kind)/3,uu+2*ee+2*self.x(a,a,0,kind,kind)-4*eu-U+2*E))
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
     if a<=b:sy.ge.append(M[a,b,l]@sy.mix-uu)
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
 sy=System(3250)
 sy.mix=np.array([sy.var(('mixture',z))for z in typ]);sy.ge.extend(sy.mix);sy.eq.append(sy.one-sum(sy.mix))
 rho=sum((w for z,w in zip(typ,sy.mix)if z[0]==2),0*sy.one)
 delta=sy.var(('delta',));sy.ge.extend((rho-delta,1.5*delta-rho,sy.one-3*delta+rho))
 mode=int(__import__('sys').argv[1])
 from dcross import foundation,initD,nextD
 foundation(sy,rho,delta)
 rho0=float(__import__('sys').argv[2])
 hi=float(__import__('sys').argv[3])
 lo=rho0
 sy.ge.extend((delta-lo*sy.one,hi*sy.one-delta))
 freqidx=sy.names.index(('freqD',))+1
 sy.ge.append((2-lo-hi)*(sy.one-delta)-(1-lo)*(1-hi)*sy.one-np.eye(1,len(sy.one),freqidx)[0])
 if mode==1:sy.eq.append(rho)
 if mode==2:sy.eq.append(sy.mix[0]-sy.one)
 p={}
 for h in range(6,H+1,3):
  x=Level(n,h,typ,sy,cap,kind,mark_max,usecat)
  initD(x,typ)
  from mCombine import newM,connectM,armM
  if int(__import__('sys').argv[6])>=1 and h<=24:newM(x,typ)
  if int(__import__('sys').argv[6])>=2 and h==9:
   from mBins import bandsJ
   bandsJ(x,typ,common,atom)
  if h>6:
   x.link(p[h-3]);nextD(x,p[h-3])
   from armsM import armPSD
   if int(__import__('sys').argv[6])>=3:armPSD(x,p[h-3])
   if int(__import__('sys').argv[6])>=1 and h<=24:
    armM(x,p[h-3]);connectM(x,p[h-3])
  p[h]=x

 print('dims',sy.d,len(sy.eq),len(sy.ge),flush=True)
 sy.eq.append(x.p-34/37*sy.one-3/37*delta)
 y=p[9];U=y.idx[1][3,'U'];raw=obs(n,9,typ,3,3,'U','U')[1]@sy.mix
 price=.54*raw+.018*rho-y.H[1][U,U]
 beta=0; fr,fd=map(float,__import__('sys').argv[4:6])
 EE=y.idx[1][3,'E']
 cost=y.H[1][U,U]-2*beta*y.H[1][U,EE]+beta**2*y.H[1][EE,EE]
 if mode in (1,2,3):val=sy.optimize(fr*rho+fd*delta-cost)
 if mode==4:val=sy.optimize(rho)
 if mode==5:val=sy.optimize(delta)
 if mode==6:val=sy.optimize(-y.H[1][U,U])
 print('finished',mode,'obj',val,'H1',y.H[1][U,U]@sy.primal,'raw',raw@sy.primal,'rho',rho@sy.primal,'delta',delta@sy.primal,sy.sol.status,flush=True)
 print('mix',[(t,round(v,7))for t,v in zip(typ,sy.mix@sy.primal)if v>1e-5])
 print('mass',np.round([a.p@sy.primal for a in p.values()],6))
 print('cross',np.round([y.H[1][i,j]@sy.primal for i in (U,EE) for j in (U,EE)],7),'alpha',beta,'D',np.round(y.JD[1]@sy.primal,7))
 print('H3',np.round([[h,L.D@sy.primal,L.mean(3,'E')@sy.primal,L.p@sy.primal]for h,L in p.items()],6))
 print('active',[(v,round(abs(sy.dual[v]).max(),5))for v,n,k in sy.psd.labels if abs(sy.dual[v]).max()>.001],flush=True)
 return sy,p
if __name__=='__main__':
 n=39;typ=[(4,)+(2,)*8,(2,)*10,(3,)+(2,)*7+(3,),(20,),(2,18),(3,17),(6,)+(2,)*7]
 if 'full'in __import__('sys').argv:typ+= [t for t in kernels(n)[0]if t not in typ]
 trial(n,36,tuple(typ),int(__import__('sys').argv[7]),'E',3)

