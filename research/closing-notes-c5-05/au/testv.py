from jumpnum import *
def env(y,t,b):
 x=y-t/2;B=t/2
 c=np.cos(np.pi*b);j=np.sin(np.pi*b)
 d=(x[:,None]-x)/2
 with np.errstate(divide='ignore',invalid='ignore'):
  k=j/(2*np.pi)*np.where(d==0,1/b,np.sinh(d)/np.tanh(b*d))/(np.sinh(b*d)**2+j*j)
 u=np.sqrt((np.cosh(b*x)*np.cosh(b*B)-c)/(np.cosh(x)+np.cosh(B)))
 return k*np.outer(u,u)
if __name__=='__main__':
 for t in [0,1,4,9,20,40]:
  for b in [.0001,.015,.05,.11,.24,.35,.48]:
   step=.13;x,M=get(b,np.exp(t),step,360);y=np.log(x)
   N=env(y,t,b)*step; R=abs(M)/N
   i,j=np.unravel_index(R.argmax(),R.shape)
   print(t,b,' '.join('%.5g'%k for k in[R.max(),y[i],y[j],R.max()/(1-2*b)]))
