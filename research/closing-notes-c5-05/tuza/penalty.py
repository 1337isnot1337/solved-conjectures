from psd import *
class Problem:
 def __init__(self,kind='tri',ps=True):
  n=5;X,A,R,M=getbase(n);self.X=X;self.M=M
  W=np.load("ww.npy").sum(0)
  self.Z=(W==0);self.n=len(X)
  self.D=[]
  # Sparse normalized balance constraints
  a=sp.diags(1/np.sqrt(A.multiply(A).sum(1).A.ravel()))@A
  self.A=a.tocsr()
  if ps:
   for k in ([3] if ps=='short' else [3,2]):
    for i,(f,B) in enumerate(blocks(5,k)):
     d=len(f);z=B@W
     l,Q=np.linalg.eigh(z.reshape(d,d))
     U=Q[:,l>1e-4]
     P=np.eye(d)-U@U.T
     # variance over all admissible K5 patterns with pattern support
     scale=(d/np.linalg.norm(B.data))*(2 if k==3 else 1)
     self.D.append((d,B*scale,P))
  if kind=='tri':self.t=M[1]+M[6]
  elif kind=='all':self.t=self.Z.astype(float)
  elif kind=='cog':
   @cache
   def good(g,n):
    if n<3:return True
    for i in range(n):
     for j in range(i):
      if all(g[pos(i,k)]==g[pos(j,k)]for k in range(n)if k!=i and k!=j) and good(pts(g,idx(tuple(k for k in range(n) if k!=i))),n-1):return True
    return False
   self.t=np.array([float(good(g,n)) for g in X])*self.Z
  else:self.t=M[int(kind)]
  self.kind=kind
  self.t=self.t.astype(float)
  self.xscale=np.maximum(1e-3,np.sqrt(a.multiply(a).sum(0).A.ravel()+sum(B.multiply(B).sum(0).A.ravel() for d,B,P in self.D)))
  self.count=0
  self.check=0
  stamp('init',kind,np.count_nonzero(self.t),ps,self.xscale.min(),self.xscale.max())
 def call(self,Y,save=False):
  x=Y/self.xscale
  h=self.A@x; g=self.A.T@h
  if save:Qlist=[]
  for d,B,P in self.D:
   z=P@(B@x).reshape(d,d)@P
   L,U=np.linalg.eigh(z)
   ids=L<0
   V=P@U[:,ids]
   D=(V*L[ids])@V.T
   g+=B.T@D.ravel()
   if save:Qlist.append(-D)
  if save:return h,Qlist,g
  f=0.5*x@g-self.t@x
  g-=self.t
  self.count+=1
  if self.count<=3 or self.count%100==0:
   stamp(self.count,'f %.5g, c·x %.5g, slack [%.4g %.4g], Werr %.5g, mag %.4g'%(f,self.t@x,g[self.Z].min(),g[self.Z].max(),abs(g[~self.Z]).max(),np.linalg.norm(x)))
  if self.count%500==0:
   np.save('p'+self.kind+'.npy',Y)
  return f,g/self.xscale
 def run(self,N,v=None):
  y=np.zeros(self.n) if v is None else np.load(v)
  res=opt.minimize(self.call,y,bounds=[(0,None) if z else (None,None) for z in self.Z],jac=True,method='L-BFGS-B',options=dict(maxiter=N,ftol=1e-15,maxcor=30,gtol=1e-10))
  stamp(res.message,res.fun);np.save('p'+self.kind+'.npy',res.x)
if __name__=='__main__':
 p=Problem(sys.argv[1],ps='short' if '--short' in sys.argv else True)
 p.run(int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 and sys.argv[3][0]!='-' else None)
