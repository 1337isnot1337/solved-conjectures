from mgram import *
import os, warnings
from scipy.optimize import linprog
from scipy.optimize import OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)
class Arc:
 def __init__(self,p,mm=.08,n=54):
  self.p=p;self.mm=mm
  # data atoms (u=P^3_xy,a=P^4_xx,b=P^4_yy,v=P^4_xy)
  # use coarse grid with refinement near typical values
  top=(p/2-mm)/p**3
  u0=1./(1.-p)
  u=np.linspace(0.,top,n+1)[:,None]
  m=p*u**2+(1-p*u)**2/(1-2*p)
  # S=(a+b)/2
  s=m+np.linspace(0.,1.,(n+2)//2)[None,:]**1.45*(top-m)
  i,j=np.where(s>=m)
  s=s[i,j]
  u=u[i,0];m=m[i,0]
  vmin=np.maximum(0.,(1-p*u)**2*2/(1-2*p) - (s-p*u*u))
  vmax=np.minimum((1-p*u)/(2*p),s-p*u*u)
  sel=vmin<=vmax
  u,s,m,vmin,vmax=[a[sel] for a in (u,s,m,vmin,vmax)]
  v=vmin[:,None]+np.linspace(0.,1.,n)[None,:]*(vmax-vmin)[:,None]
  # maximal feasible half difference by Cauchy on D
  def ext(x):return np.repeat(x,n)
  r=ext(s-p*u*u);q=ext((1-p*u)**2/(1-2*p))
  v=v.ravel();m,s,u=map(ext,(m,s,u))
  h=np.minimum(top-s,np.sqrt(np.maximum(0.,(r-q)**2-(v-q)**2)))
  h=np.minimum(h,np.maximum(0.,1./p-s))
  s,u,v=np.tile([s,u,v],2)
  d2=np.r_[np.zeros_like(h),h*h]
  atoms=np.stack([np.ones(len(u)),u,v,s])
  M=(atoms[:,None,:]*atoms[None,:,:])[np.tril_indices(4)]
  self.Q=np.vstack([M,d2])
  d=np.array([1,p**-3,p**-4,p**-4,p**-4])
  H=np.eye(5)
  H[3:,3:]=[[.5,.5],[.5,-.5]]
  J=np.einsum('ij,kl,jlm->ikm',H*d,H*d,T)
  self.P=np.vstack([J[np.tril_indices(4)],J[4,4]])
  self.r=np.arange(0,len(u),max(1,len(u)//850))
  self.C=[]
  for a in (.0,.05,.1,.15,.2,.25,.3):
   z=(1-a)**2+2*a*u-v
   t=s+a*a/p-(1-a)**2
   self.C.append(np.arcsin(np.clip(z/np.sqrt(t*t-d2),-1.,1.)))
  self.C=np.stack(self.C)
 def sep(self,x):
  b=self.P@x
  d=len(b)
  top=np.pi*(.5-self.mm/self.p)
  # mixture
  w=np.r_[-b,np.zeros(len(self.C))]
  N=len(self.C)
  A=np.vstack([self.Q,-self.C]).T
  for it in range(40):
   a=linprog(w,A_ub=A[self.r],b_ub=np.zeros(len(self.r)), A_eq=np.r_[np.zeros(d),np.ones(N)][None,:],b_eq=[1.],bounds=[(-1.e2,1.e2)]*d+[(0,1)]*N,method='highs-ds',options={'threads':1,'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
   if not a.success:raise RuntimeError(a.message)
   lam=a.x[:d]
   r=top*self.P[0]-lam@self.P
   vv=A@a.x
   if r@x>=-1e-10 or max(vv)<2e-8:break
   k=np.argsort(-vv)
   self.r=np.unique(np.r_[self.r,k[:min(95,(vv>1e-8).sum())]])
  print('arc new',it,len(self.r),'gain',round(-r@x,9),'sampviol',round(max(vv),8),'a',a.x[d:].round(3),flush=True)
  if r@x< -1.e-9:return [r]
  return []
if __name__=='__main__':
 import sys,time
 t=time.process_time(); p=.29
 x=np.load(sys.argv[1])[-410:]
 for k in [36,56,77]:
  h=Arc(p,n=k);print(k,h.Q.shape);h.sep(x);print('time',time.process_time()-t)

