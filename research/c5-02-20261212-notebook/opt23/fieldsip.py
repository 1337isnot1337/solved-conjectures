import base as b
from base import np,E,M,Z,lin,G,sp,D,note
from scipy.optimize import linprog,OptimizeWarning
from scipy.linalg import svd
import warnings,time,sys
warnings.filterwarnings('ignore',category=OptimizeWarning)
# A=all pairs of same signs not linked, B=all different signs not linked, M=missed, C=cross
# For each mark, moments x^i y^j i+j<=4. Pair law is symmetric.
def monorows(p):
 def z(i,j):return (E(i,j)-2*M(i,j))/p
 def mono(i,j):return np.prod([z(0,2+k) for k in range(i)]+[z(1,5-k) for k in range(j)]+[np.ones(len(G))],axis=0)
 r=[]
 for i in range(5):
  for j in range(min(i,4-i)+1):
   for a,v in enumerate([(1-E(0,1))*(Z(0)==Z(1)),(1-E(0,1))*(Z(0)!=Z(1)),M(0,1),E(0,1)-M(0,1)]):
    r.append(lin(mono(i,j)*v))
 return np.array(r)
class Test:
 def __init__(self,p,n,m=.08):
  self.p=p;self.n=n;self.m=m
  self.z=z=np.linspace(0.,1.,n)
  x,y=self.ij=np.triu_indices(n)
  I=np.eye(n)
  V=I[x].T;W=I[y].T
  R=(V+W)/2
  t=z[x];u=z[y]
  B=sp.block_diag([]) if False else np.concatenate([.5*(t**i*u**j+t**j*u**i)[None,:] for i in range(5) for j in range(min(i,4-i)+1)])
  B=np.kron(B,np.eye(4)).reshape(-1,B.shape[1],4).transpose(0,2,1)
  A=np.ones(4)
  def rhs(x):return np.stack([r*x for r in A],axis=1)
  eq=[B,rhs(-p*R)+np.array([0,0,1,1])[None,:,None]*R[:,None,:],rhs(-p*z[:,None]*R)+np.array([0,0,-1,1])[None,:,None]*R[:,None,:]]
  # sum_v h_v= p-2m, conditioned on a root of either sign
  for mask in [[1,0,1,0],[0,1,0,1]]:
   eq.append(np.array(mask)[None,:,None]*(V*(u[None,:]+1)+W*(t[None,:]+1))[:,None,:]/2-rhs((1-m/p)*R))
  B=np.concatenate(eq).reshape(-1,4*len(x))
  f=monorows(p)
  self.R=R
  self.F=np.vstack([f,np.zeros((len(B)-len(f),D))]);self.B=B
  # impose stationary positive/negative sign mass law unconditional degree f optional other cuts
  self.U=[]
  for step in range(1,n):
   for di in (-2,0,2):
    a,b=(z<=z[step-1]),(np.arange(n)<min(n,max(0,step+di)))
    self.add(a*1.,b*1.)
  for k in range(1,n):
   a,b=(z<z[k])*1.,z*0.
   self.add(a,1.-a)
  for step in np.linspace(.5,1.,6):
   f=(1.-z/step)**2;self.add(f,f)
  self.add(z*0.,z*0.)
 def add(self,a,b):
  # v complementary uncovered in high field, a,b for U where reoptimize.
  x,y=self.ij;m,p=self.m,self.p
  t=self.z[x];u=self.z[y]
  z,w=(a+b)/2,(a-b)/2
  h=p/2*(t*z[x]+u*z[y])
  ab,ot=z[x]*z[y],w[x]*w[y]
  A=ab+ot;B=ab-ot
  v=np.stack([h+m*A,h+m*B,h+m*A,h-(1.-m)*B],axis=0)
  self.U.append(v.ravel())
  # flip on U
  v=np.stack([h,h,h+A,h-B],axis=0)
  self.U.append(v.ravel())
  # Mantel on U
  v=np.stack([.5*A,.5*B,-.5*A,-.5*B],axis=0)
  self.U.append(v.ravel())
 def sep(self,x):
  v=self.F@x
  c=np.r_[v,np.zeros(len(self.U))]
  l=len(v)
  Y=np.vstack([self.B,-np.stack(self.U)])
  # min Vw with Y.T w >=0
  with warnings.catch_warnings():
   warnings.simplefilter("ignore")
   r=linprog(c,A_ub=-Y.T,b_ub=np.zeros(Y.shape[1]),bounds=[(-1.,1.)]*l+[(0.,1.)]*len(self.U),method="highs-ipm",options={"threads":1,"maxiter":125,"run_crossover":"off","dual_feasibility_tolerance":1e-8,"primal_feasibility_tolerance":1e-8})
  if not r.success:raise ValueError(r.message)
  note('field sep',r.fun,np.min(r.x@Y),len(self.U))
  if r.fun < -1.e-9:return [r.x[:l]@self.F]
  return []
if __name__=='__main__':
 import os
 n=int(os.getenv("NF","18"))
 q=Test(.29,n)
 note('prepared',q.B.shape)
 for f in sys.argv[1:]:
  note(f)
  q.sep(np.load(f)[:D])
