from jumpnum import *
def env(x,t):
 b=t/2
 d=x[:,None]-x
 with np.errstate(divide='ignore',invalid='ignore'):
  p=nps=np.where(d==0,1,2*np.sinh(d/2)/d)/(d*d+4*np.pi*np.pi)
 y=x-b
 r=np.sqrt((y*y+np.pi*np.pi+b*b)/(np.cosh(y)+np.cosh(b)))
 return p*np.outer(r,r)
for t in [0,2,6,15]:
 for b in [.00001,.001,.05,.1,.24,.35,.48]:
  x,M=get(b,np.exp(t),.16,125);y=np.log(x)
  g=1-b
  N=env(g*y,g*t)*g*.16
  R=abs(M)/N
  i,j=np.unravel_index(R.argmax(),R.shape)
  print(t,b,' '.join('%.5g'%k for k in[R.max(),y[i],y[j],np.linalg.eigvalsh(N)[-1]]))
