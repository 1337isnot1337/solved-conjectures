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
def test(s,expo,k=0):
 G,J,w=gen(s,3000)
 rng=np.random.default_rng(12345)
 K=rng.uniform(0,4,(len(G),2,2));Z=K@K.swapaxes(1,2)+np.eye(2)*.1
 if k: Z=G.copy()
 R=rng.normal(size=(len(G),2))
 h=.0005
 def f(t):
  A=Z.copy()
  for i in [0,1]:A[:,i,i]*=(1+t*R[:,i])**(1.)
  return cost(s,w,power(A,1/expo))
 U=(f(h)+f(-h)-2*f(0))/(h*h*(np.linalg.eigvalsh(Z)[:,-1])**(s/expo))
 print(s,expo,k,'F min',np.nanmin(f(0)),'d2 min,frac',np.nanmin(U),(U<-.000001).sum()/len(U))
for s in [2.,2.5,3.,3.3,4.,7.,15.]:
 for e in [s/2]:
  test(s,e)
