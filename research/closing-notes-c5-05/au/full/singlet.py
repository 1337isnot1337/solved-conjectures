import numpy as np
def gen(n,s,seed=42):
 R=np.random.default_rng(seed)
 x=np.exp(R.uniform(-3,3,n));y=1+0*x;c=R.uniform(.03,.99,n)*x**.5
 G=np.array([[x,c],[c,y]]).transpose(2,0,1)
 def pow(G,t):
  a,U=np.linalg.eigh(G)
  return (U*(np.maximum(0,a)**t)[:,None,:])@U.swapaxes(1,2)
 T=pow(G,s-1)
 k=T[:,0,1]
 lo=k/T[:,0,0];hi=T[:,1,1]/k
 d=np.exp(R.uniform(-3.5,3.5,n))*lo
 use=(np.arange(n)%3==1);d[use]=(lo[use]+hi[use])/2
 d[np.arange(n)%3==2]=hi[np.arange(n)%3==2]*np.exp(R.uniform(0,4,len(d[np.arange(n)%3==2])))
 u=k/d;v=k*d
 w=u/(x+c*d)**(s-1);z=v/(y+c/d)**(s-1)
 a=(u-T[:,0,0])/x**(s-1);b=v-T[:,1,1]
 return x,y,c,w,z,a,b,lo,hi,d
def test(s,n=10000):
 x,y,c,w,z,a,b,lo,hi,d=gen(n,s)
 R=np.random.default_rng(3450)
 def cost(X,Y,C):
  e=((X-Y)**2+4*C*C)**.5
  T=((X+Y+e)*.5)**s+((X+Y-e)*.5)**s
  l=np.full_like(X,-38);u=-l
  for i in range(47):
   m=(l+u)*.5;off=2*m+np.log(w/z)+(s-1)*(np.log(X+np.exp(m)*C)-np.log(Y+np.exp(-m)*C))
   u=np.where(off>0,m,u);l=np.where(off>0,l,m)
  h1=w*(X+np.exp(m)*C)**s;h2=z*(Y+np.exp(-m)*C)**s
  return (T+a*X**s+b*Y**s-h1-h2)/(T+abs(a)*X**s+abs(b)*Y**s+h1+h2)
 f=.001
 A=cost(x*np.exp(f),y,c)+cost(x*np.exp(-f),y,c)
 B=cost(x,y,c*np.exp(f))+cost(x,y,c*np.exp(-f))
 C=cost(x*np.exp(f),y,c*np.exp(f))+cost(x*np.exp(-f),y,c*np.exp(-f))-A-B
 neg=np.linalg.eigvalsh(np.array([[A,C/2],[C/2,B]]).transpose(2,0,1))[:,0]/f**2
 X=np.exp(R.uniform(-5,5,n));Y=y;Z=R.uniform(.001,.999,n)*X**.5
 c0=cost(X,Y,Z)
 pure=cost(X,Y,X**.5)
 k=neg.argmin()
 print(s,[(i.sum(),(neg[i]<-1.e-6).sum(),(c0[i]<-1.e-8).sum(),(pure[i]<-1.e-8).sum()) for i in [(a<=0)&(b<=0),a>0,b>0]],np.round([xx[k] for xx in (neg,x,c,w,z,a,b,lo,hi,d)],5),flush=True)
for s in [1.5,2.,2.5,3.,3.1,4.,5.,8.,20.]:test(s)
