from lamarg import *
from scipy.optimize import linprog,OptimizeWarning
import warnings
warnings.filterwarnings('ignore',category=OptimizeWarning)
def moments(p):
 for i in range(5):
  v=np.ones(len(I))
  for j in range(1,i+1):
   v*=((E(0,j)-2*M(0,j))[I])/p
  yield markmat(np.zeros(len(I),int),I,v)
def loc(p):
 for r in (1,2,3):
  for key in np.unique(code(r)[I]):
   J=I[code(r)[I]==key]
   k=np.arange(r,r+1)
   z,u=ff(r,k,J),ff(r,k+1,J)
   vals=np.unique(z)
   n=len(vals)
   a=n*np.searchsorted(vals,z)+np.searchsorted(vals,u)
   if r<3:
    for i in range(r):
     h=(E(i,4)[J]-2*M(i,4)[J])/p
     if r==1:
      hh=(E(i,3)[J]-2*M(i,3)[J])/p
      yield n,vals,markmat(a,J,h*(1.-hh))
     for v in (h,1.-h):
      yield n,vals,markmat(a,J,v)
def env(z):
 t=.689157736645
 return np.where(z>t,np.arcsin(z),np.arcsin(t)+(z-t)/np.sqrt(1-t*t))
class Lambda:
 def __init__(self,p=.29,mm=.08,N=49):
  self.p=p
  self.H=sp.vstack(list(moments(p))).toarray()
  a=1.-2.*mm/p
  z=np.linspace(0,1,N)
  l,u=np.meshgrid(z[z<a],z[z>a])
  m=((u-a)[None,:,:]*l[None,:,:]**np.arange(5)[:,None,None]+(a-l)[None,:,:]*u[None,:,:]**np.arange(5)[:,None,None])/(u-l)[None,:,:]
  m=m.reshape(5,-1)[[0,2,3,4]]
  self.H=self.H[[0,2,3,4]]
  z=np.r_[0,np.linspace(.685,.995,29),1.]
  K=np.pi*(.5-mm/p)
  self.P=np.vstack([np.tile(m,(1,len(z))),np.kron(z[None,:],m),np.repeat(env(z)-K,m.shape[1])[None,:]])
  self.B=np.vstack([np.c_[self.H@proj,np.zeros((4,DY))],np.c_[np.zeros((4,D)),self.H],np.zeros((1,D+DY))])
  # numerical scale via right inverse square root on P, leave last entry special
  w,v=np.linalg.eigh(self.P[:8]@self.P[:8].T)
  A=np.eye(9);A[:8,:8]=v.T/np.sqrt(w[:,None]/self.P.shape[1])
  self.P=A@self.P
  self.B=A@self.B
 def sep(self,x):
  j=np.r_[x[:D],x[-DY:]]
  b=self.B@j
  r=linprog(b,A_ub=-self.P.T,b_ub=np.zeros(self.P.shape[1]),bounds=[(-1,1)]*8+[(0,12)],method='highs-ds',options={'threads':1,'dual_feasibility_tolerance':1.e-9,'primal_feasibility_tolerance':1.e-9})
  if not r.success:raise ValueError(r.message)
  note('LM separation',r.fun,'mean',x[-DY:].sum(),'penalty',r.x[-1])
  if r.fun<-1.e-8:
   r=r.x@self.B
   yield np.r_[r[:D],np.zeros(len(x)-D-DY),r[D:]]
if __name__=='__main__':
 import sys
 m=Lambda()
 for z in sys.argv[1:]:
  x=np.load(z)
  note(z,list(np.linalg.norm(a) for a in m.sep(x)))

