from models import *
def f(s):
 return np.log(1+s+s*s)-s
def dif(a):
 F,G=fg(a)
 u,s,v=np.linalg.svd(a,full_matrices=False)
 risk=np.log(F) if F>0 else F-10
 gp=(s*(1-s)/(1+s+s*s))
 return risk-f(s).sum(),G/max(F,1.e-5)-(u*gp)@v
def trial(n,r,g):
 def score(x):
  M=x.reshape(n,n)
  t=np.linalg.norm(M)
  a=M*r/t
  val,d=dif(a)
  return val,(d*r/t-M*((d*M).sum()*r/t**3)).ravel()
 best=100
 for i in range(36):
  x=g.normal(size=(n,n)); x/=np.linalg.norm(x)
  res=minimize(score,x.ravel(),jac=True,method='BFGS',options={'maxiter':90,'gtol':1e-8})
  a=res.x.reshape(n,n);a*=r/np.linalg.norm(a)
  if res.fun<best:best=res.fun;B=a
 print(n,r,round(best,9),np.linalg.svd(B,compute_uv=False),flush=True)
 if best<-.0000001:
  print(B)
if __name__=='__main__':
 g=np.random.default_rng(2501)
 for n in range(2,8):
  for x in [1.0,0.7]:
   trial(n,x,g)
