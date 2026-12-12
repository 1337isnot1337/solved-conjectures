from trial import *
def cost(s,w,Z):
 x,y,g=Z[:,0,0:1],Z[:,1,1:],Z[:,1,0:1]
 a,b=w[:,0],w[:,1]
 l=np.full_like(a,-36);u=-l
 for i in range(36):
  m=(l+u)*.5
  off=(2*m+np.log(a/b)+(s-1)*(np.log(x+np.exp(m)*g)-np.log(y+np.exp(-m)*g)))
  u=np.where(off>0,m,u);l=np.where(off>0,l,m)
 f=a*(x+g*np.exp(m))**s+b*(y+g*np.exp(-m))**s
 return (np.maximum(0,np.linalg.eigvalsh(Z))**s).sum(axis=1)-f.sum(axis=1)
def test(s,M=3000,alpha=1,e=1,one=False):
 G,J,w=gen(s,M)
 rng=np.random.default_rng(53);sh=lambda:np.exp(rng.uniform(-.5,.5,M))
 if one:w=np.zeros_like(w);w[:,0,0]=1;w[:,1,0]=sh()**3
 x=sh();y=sh();g=(x*y)**.5*rng.uniform(.001,.96,M)
 Z=np.array([[x,g],[g,y]]).transpose(2,0,1)
 h=.0004
 def f(t,u):
  A=Z.copy();A[:,0,0]*=(1+h*t)**(1/e);A[:,1,1]*=(1+h*u)**(1/e); A[:,0,1]=A[:,1,0]=g*((1+h*t)*(1+h*u))**((1-alpha)/(2*e))
  return cost(s,w,A)-(A[:,0,0]**2*(1-w[:,0].sum(axis=1))+A[:,1,1]**2*(1-w[:,1].sum(axis=1)) if one else 0)
 D=f(0,0)
 a=(f(-1,0)+f(1,0)-2*D)/(h*x**(s/2))**2
 b=(f(0,-1)+f(0,1)-2*D)/(h*y**(s/2))**2
 c=(f(1,1)-f(1,-1)-f(-1,1)+f(-1,-1))/(4*(x*y)**(s/2)*h*h)
 H=np.array([[a,c],[c,b]]).transpose(2,0,1)
 low=np.linalg.eigvalsh(H)[:,0]
 scale=(1+w[:,1].sum(axis=1))+(x/y+y/x)**.5
 i=(low/scale).argmin()
 print(s,alpha,e,(low/scale<-.00005).sum(),round((low/scale).min(),7),flush=True)
if __name__=='__main__':
 for s in [3.,4.,7.,15.]:
  for a in [1.,s/2,s*.75,s]:
   for ex in [1.,s/2,s]:
    test(s,750,a,ex)
