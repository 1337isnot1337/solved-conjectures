from strob import hp, hpbuild,optimize, slopes, np,t,cwr,combinations,c0,g0
S=[0,1,2,3]; T=4; U=5
B=[(0,2),(0,3),(1,2),(1,3)]
def template():
 for i,j in B:yield i,j,None,.5
 for k in S:yield k,T,None,.5
 for i,j in B:
  for k in (i,j):yield k,T,(i,j),g0
  yield T,U,(i,j),.5
 yield T,U,None,.51627
 for i in S+[T]:yield i,None,None,None
class Sq:
 def __init__(self,i,j,A,g,M=5):
  self.i,self.j,self.A,self.g=i,j,A,g
  V=S+[T,U]
  def adj(k,l):
   if k==l:return True
   k,l=sorted((k,l))
   if l<4:return (k,l) in B
   return not(l==T and A is not None and k not in A)
  E=[(k,k) for k in S]+B+[z for z in cwr(V,2) if z[1]>=4 and adj(*z)]
  self.E=E
  eye=np.eye(len(E)+1)
  blank=np.zeros(len(E)+1)
  def var(u,v):
   return eye[E.index(tuple(sorted((u,v))))] if adj(u,v) else blank
  def profile(x):return sum(var(u,v) for u,v in combinations(x,2))
  W=[];b=[]
  def add(line,bd):W.append(line);b.append(bd)
  for k in V:add(var(k,k),0)
  for m in range(2,M+1):
   for x in cwr(V,m):
    if x[0]!=x[-1] and all(adj(k,l) for k,l in combinations(x,2)) and (m<=4 or max(x)<4):add(profile(x),1)
  if j!=None:
   y=var(i,j); add(-y,0)
   add(eye[-1]-(1-g)*y,0)
   add(eye[-1]-(1-2*g)*y,g*c0)
  self.key=len(W)
  for k in range(8):add(-eye[k],10.);add(eye[k],10.)
  self.mat=np.array(W);self.b=np.array(b)
  self.h=hpbuild(W,b,len(E)+1)
  self.w=np.array([[var(k,u) for u in S] for k in (i,j if j!=None else i)])
  self.sc=eye[-1]
 def update(self,box):
  for k,d in enumerate(box):self.h.changeRowBounds(self.key+k,-hp.kHighsInf,d)
 def oracle(self,w,s):
  out=[]
  pw=w[:4]@self.w
  for mode in (['one'] if self.j is None else ['high','low'] if self.j>=4 else ['high']):
   if mode!='one' and w[4]<=1e-8:continue
   aa=np.array(s if self.j!=None else [(1.,0.)])
   obj=aa@pw+(self.sc*w[4] if mode=='high' else 0.)
   ct=-t*aa.sum(axis=1)+(w[4]*(1-self.g)/2 if mode=='low' else 0.)
   mx=-1e6;win=None
   for ab,u,r in zip(aa,obj,ct):
    v,opt,d=optimize(self.h,-u)
    if v is None:
     self.h.clearSolver();v,opt,d=optimize(self.h,-u)
     if v is None:continue
    if r-v>mx:
     mx=r-v;win=opt,ab
     if mx>.0005:break
   if mx>-1e-7:
    opt,ab=win
    val=opt[-1] if mode=='high' else (1-self.g)/2 if mode=='low' else 0.
    vec=np.r_[ab@(self.w@opt),val]-sum(ab)*t
    out.append((mx,vec,(self.i,self.j,self.A,mode),ab,opt[:8]))
  return out
class STrial:
 def __init__(self,s=slopes([0.,.45,.63,.8,.9,.97,1.])):
  self.fam=[Sq(*args) for args in template()]
  self.s=s
 def run(self,box,v=False,init=np.array([.03,.03,.03,.03,.88])):
  for f in self.fam:f.update(box)
  h=hpbuild([-np.eye(6)[k] for k in range(5)]+[np.r_[np.ones(5),0],np.r_[-np.ones(5),0],np.r_[np.zeros(5),1.]],[0.]*5+[1.,-1.,1.],6)
  w=init;cuts=[]
  for it in range(40):
   new=sum((f.oracle(w,self.s) for f in self.fam),[])
   if v:print(it,w.round(4),sorted([(round(c[0],5),str(c[2])) for c in new],reverse=True)[:3],flush=True)
   if not new:return True,w,it,[]
   for row in new:h.addRow(-hp.kHighsInf,0,6,np.arange(6),np.r_[row[1],1.])
   cuts.extend(new)
   obj,sol,d=optimize(h,np.r_[np.zeros(5),-1.])
   if obj>-1.05e-7:
    use=[(item,-y) for item,y in zip(cuts,d[8:]) if -y>1e-7]
    return False,np.array(sol),it,use
   w=np.array(sol[:5])
  return False,w,40,[]
def point(h,p):
 return np.r_[np.stack([h,-np.array(h)],axis=1).flatten(),np.stack([-np.array(p),p],axis=1).flatten()]
def sym(h1,h2,p):return point([h1,h1,h2,h2],[p]*4)
def report(s,box,v=False):
 yes,w,it,use=s.run(box,v)
 print(yes,w.round(5),it,[(round(y,3),x[2]) for x,y in use],flush=True)
if __name__=='__main__':
 s=STrial()
 for p in [.527,.55,.586,.6,.65,.7,.75,.8,.85,.9,.95,1.]:
  y=max((k*k*p-1)/(k*(k-1)) for k in [2,3,4])
  for h1 in [y,p, max(2*p-1,(3*p-1)/3)]:
   h2=max((i*j*p-1-i*(i-1)*h1/2)/(j*(j-1)/2) for j in range(2,7) for i in range(1,7-j+1))
   print('task',p,round(h1,4),round(h2,4),end=' ')
   report(s,sym(h1,h2,p))
