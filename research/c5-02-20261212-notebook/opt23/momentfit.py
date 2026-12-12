import kernel
from kernel import *
import scipy.linalg as la
from scipy.optimize import least_squares
def fit(x,p,T=60):
 m,k=normalized(x,p)
 H=[(i/T,j/T) for i in range(T) for j in range(i+1) if i+j<=T]
 u,v=np.array(H).T
 sym=lambda f: (f(u,v)+f(v,u))/2
 B=[]; y=[]
 for i in range(6):
  for j in range(min(i,5-i)+1):
   B.append(np.r_[sym(lambda a,b:a**i*b**j),0])
   y.append(k[i,j])
 B.append(np.r_[sym(lambda a,b:1./(1-a)/p),1.]);y.append(m[0])
 B=np.array(B);y=np.array(y)
 U,e,V=la.svd(B,full_matrices=False)
 w=(U.T@y)/e
 # nonlinear fit symmetric exponential law
 def F(z,hess=False):
  a=np.exp(np.minimum(z@V,15))
  if hess:return (V*a)@V.T
  return V@a-w
 sol=least_squares(F,V@np.full(V.shape[1],np.log(.12/V.shape[1])),jac=lambda z:F(z,True),gtol=1.e-14,ftol=1.e-14,xtol=1.e-14,max_nfev=500)
 a=np.exp(sol.x@V)
 note('fit',sol.nfev,la.norm(B@a-y),la.norm(F(sol.x)))
 C=np.zeros((T+1,T+1))
 r,s=np.rint(T*u).astype(int),np.rint(T*v).astype(int)
 C[r,s]=a[:-1]/2
 C+=C.T
 mass=np.r_[C.sum(1)[:-1]/(1.-np.arange(T)/T)/p,a[-1]]
 A=p*mass-C.sum(1)
 print('mass',mass.round(4))
 t=np.arange(T+1)
 cuts=np.where(t[None,:]<=t[:,None],1.,-1.)
 v=((1.+cuts)*A).sum(1)+.5*(C.sum()+(cuts*(cuts@C)).sum(1))
 print('monotone',v.min(),np.argmin(v)/T)
 rng=np.random.default_rng(59)
 choices=rng.integers(2,size=(500,T+1))*2.-1.
 for i in range(12):
  old=choices.copy()
  for j in rng.permutation(T+1):
   g=A[j]+choices@C[j]-choices[:,j]*C[j,j]
   choices[:,j]=np.where(g>0,-1.,1.)
  if np.array_equal(old,choices):break
 vc=((1.+choices)*A).sum(1)+.5*(C.sum()+(choices*(choices@C)).sum(1))
 print('best',vc.min(),np.nonzero(choices[np.argmin(vc)]>0)[0])
if __name__=='__main__':fit(np.load(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]))
