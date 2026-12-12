import lpl
import lamsep
import mgram
from lpl import np, D, UD, s, laa, sp, note
from scipy.optimize import linprog
nvar=s.D+D+UD+laa.DY
u=slice(s.D,s.D+D);v=slice(s.D+D,s.D+D+UD)
def rows(pa):
 t=np.load('tracecache.npz')
 Q=t['q'];L=t['l']
 b=np.zeros((7,nvar));c=np.zeros((6,nvar));a=np.zeros((2,nvar))
 b[:,u]=Q/pa**np.arange(2,9)[:,None]-1.
 c[:,v]=L/pa**np.arange(2,8)[:,None]-1.
 a[:,u]=mgram.T[3,3:]/pa**9-2*b[2,u]-1.
 return b,c,a
class Test:
 def __init__(self,p=.29,m=.08,ns=100,strong=True):
  self.b,self.l,self.a=rows(p)
  z=1/p-1
  h=-1/z
  # b[0]=z,b[1]=-1; l0=zQ
  y=np.r_[np.linspace(0,.65,10),np.linspace(.68,.9,23),.95,.9999]
  x=np.r_[np.linspace(-.90,-.73,18),np.linspace(-.724,-.63,22),np.linspace(-.625,.625,ns)]
  nv=len(y)*len(x)
  U=np.arange(nv)
  I=U//len(x);J=U%len(x)
  Y=y[I];X=x[J]
  E=np.array([X**i for i in range(7)])
  S=np.vstack([E[[0,2,3,4,5,6]],(E*Y)[[0,2,3,4,5]]])
  W=np.vstack([self.b[[0,2,3,4,5,6]],self.l[[0,2,3,4,5]]])
  L,R=np.linalg.eigh(S@S.T/nv)
  P=R.T/np.sqrt(L[:,None])
  # force sum mu_l,s * (s−h) =0
  def mat(r,d):return sp.coo_matrix((d,(U,r)),shape=(nv,r.max()+1)).tocsr()
  A=[sp.csr_matrix((P@S).T),mat(I,X-h)]
  B=[P@W,np.zeros((len(y),nvar))]
  self.nd=sum(len(t) for t in B)
  K=np.pi*(.5-m/p)
  A+=[sp.csr_matrix((lamsep.env(Y)-K)[:,None])]
  B+=[np.zeros((1,nvar))]
  A+=[mat(J,(1.-X)/(1.+Y)-1. if strong else -(Y+X))]
  B+=[np.zeros((len(x),nvar))]
  # E Var(A|l)>=0 via all linear (o+t*l) regression residuals or piecewise
  # local a bound
  amin=p/(1-p);amax=(p/2-m)/p**3-1
  A+=[mat(I,z*X**2-amax)]
  B+=[np.zeros((len(y),nvar))]
  # a² ≥ E[ (2t(l)a−t(l)^2)]/z measured by total second
  # additional incidence over small range via upper cuts independent per lambda
  t=np.linspace(amin,1.1,29)
  # add aux "b" for each lambda. slack: sum_j mu_{ij} (2t z*X²-t²) <= z*b_i ; sum b_i <= R.
  N=len(I)
  T=sp.coo_matrix(((2*t[None,:]*z*X[:,None]**2-t[None,:]**2).ravel(),(np.repeat(U,len(t)),(I[:,None]*len(t)+np.arange(len(t))[None,:]).ravel())),shape=(N,len(y)*len(t))).tocsr()
  A.append(T);B.append(np.zeros((T.shape[1],nvar)))
  A.append(sp.csr_matrix((nv,1)));B.append(z*self.a[0,None,:])
  U=sp.hstack(A)
  self.A=sp.vstack([U,sp.hstack([sp.csr_matrix((len(y),U.shape[1]-len(y)*len(t)-1)),-sp.kron(sp.eye(len(y)),np.ones((1,len(t)))),np.ones((len(y),1))])],format='csr')
  self.B=np.vstack(B)
  self.num=len(y)
  note('LP',self.A.shape,self.A.nnz)
 def inspect(self,x):
  print('t',self.b@x,'l',self.l@x,'a',self.a@x,flush=True)
 def sep(self,x):
  # min Y c. lambda free, nu>=0 inequality, Y lambda + e nu >=0
  b=self.B@x
  r=linprog(b,A_ub=-self.A,b_ub=np.zeros(self.A.shape[0]),bounds=[(-1,1)]*self.nd+[(0.,10.)]*(len(b)-self.nd),method='highs-ds',options={'threads':1,'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8,'maxiter':5000})
  if not r.success:raise ValueError(r.message)
  note("spec sep",r.fun,r.x[self.nd],r.x[-1])
  if r.fun< -1.e-7:yield r.x@self.B
if __name__=='__main__':
 import sys
 for arg in sys.argv[1:]:
  x=np.load(arg)
  for t in (True,False):
   q=Test(strong=t)
   q.inspect(x)
   for a in q.sep(x):print('norm',np.linalg.norm(a))

