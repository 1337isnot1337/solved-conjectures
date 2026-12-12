from models import *
g=np.random.default_rng(2026)
def grad(x):
 u,s,v=np.linalg.svd(abs(x),full_matrices=False)
 a=x/s[0];f,d=fg(a)
 return f,a,(d - ((d*a).sum())*np.outer(u[:,0],v[0])*np.sign(x))/s[0]
for n in (2,3,4,5,7):
 best=100
 for i in range(80):
  a=g.normal(size=(n,n))
  if i%4==1:a=abs(a)
  if i%4==2:a[0,0]*=3
  if i%4==3:a*=g.uniform(size=n)
  sign=np.sign(a)
  def v(x):
   f,b,y=grad(x.reshape(n,n)*sign)
   return f,(y*sign).ravel()
  x=abs(a.ravel());x/=np.linalg.norm(x)
  z=minimize(v,x,method='L-BFGS-B',jac=True,bounds=[(1.e-8,None)]*len(x),options={'maxiter':120})
  if z.fun<best-1e-6:
   best=z.fun;f,b,y=grad(z.x.reshape(n,n)*sign)
   print(n,i,round(f,7),round(np.linalg.norm(b),6),np.round(b,3),flush=True)
  if best<1:break
