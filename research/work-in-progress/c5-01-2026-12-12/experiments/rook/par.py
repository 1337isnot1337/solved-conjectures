from models import *
def coeff(a):
 m,n=a.shape;k=m+n;K=1<<k
 # product (1+sum x_i*b) on column dual first. use e^(W) exact
 c=np.zeros(K);c[0]=1.
 ea=np.exp(a.sum())
 for i in range(m+n):
  d=a[i].sum() if i<m else a[:,i-m].sum()
  l=1<<i
  c[l:2*l]=-d*c[:l];c[:l]*=1-d
 # easier: nilpotent multiplications (I+M) for each vertex
 for i in range(m):
  for j in range(n):
   u=c.reshape(-1,2,1<<(m+j-i-1),2,1<<i)
   z=a[i,j]*(u[:,0,:,0]-u[:,1,:,0]-u[:,0,:,1]+u[:,1,:,1])
   u+=z[:,None,:,None,:]
 return c*ea
def data(a):
 c=coeff(a/2)
 f=fg(a)[0];F=fg(a/2)[0];assert abs(F-c[0])<1e-7
 s=np.array([i.bit_count() for i in range(len(c))])
 d=np.bincount(s,c*c)
 assert abs(d[::2].sum()-d[1::2].sum()-f)<1e-6,(f,d)
 print(round(f,4),round(F*F-1-d[1::2].sum(),5),round(d[1::2].sum(),4),np.round(d[:7],4))
if __name__=='__main__':
 g=np.random.default_rng(1)
 for n in (1,2,3,4,6,8):
  print(n)
  for a in [np.ones((n,n))/n,np.ones((n,n))/-n,np.ones((1,n))/np.sqrt(n),np.ones((1,n))/-np.sqrt(n),np.eye(n)/np.sqrt(n)]:
   data(a)
 data(np.array([[-.442,.507],[.507,.54]]))
