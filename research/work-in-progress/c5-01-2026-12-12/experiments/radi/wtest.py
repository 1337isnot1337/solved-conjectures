from models import *
def objective(a,kind):
 n=len(a); r=np.r_[a,a.T]
 v=r.sum(1); s=(r*r).sum(1)
 f,d=fg(a)
 H=np.zeros((2*n,2*n));H[:n,n:]=a;H[n:,:n]=a.T
 w=np.linalg.solve(np.eye(2*n)+H,np.r_[(a*d).sum(1),(a*d).sum(0)])
 if kind=='all': return f,s,w
 if kind==0:return w@s
 if kind==1:return w.sum()
 if kind==2:return w.min()
 if kind==3:return (f-w).min()
 if kind==4:return np.sum((1.-w/f)**2)-2*n
 if kind==5:return max(w@s, w.sum())
g=np.random.default_rng(1305)
print(objective(np.array([[-.4,.5],[.5,.55]]),'all'))
for n in [2,3,4]:
 for kind in [0,1,2,3,5]:
  def score(x):
   M=x.reshape(n,n);t=np.linalg.norm(M);a=M*.99999/t
   return objective(a,kind)
  best=100
  for i in range(8):
   x=g.normal(size=n*n);x/=np.linalg.norm(x)
   x=minimize(score,x,method='BFGS',options={'maxiter':68,'gtol':1e-7}).x
   a=x.reshape(n,n)*.99999/np.linalg.norm(x)
   d=score(x)
   if d<best-1e-6:
    best=d;M=a
  f,s,w=objective(M,'all')
  print(n,kind,round(best,7),round(f,6),np.round(w,4),np.round(M,4),flush=True)
