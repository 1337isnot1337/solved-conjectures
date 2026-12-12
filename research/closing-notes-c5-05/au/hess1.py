import numpy as np
np.seterr(divide='ignore',invalid='ignore')
def test(n,s,seed,mode):
 ran=np.random.default_rng(seed)
 def logu(a,b):return np.exp(ran.uniform(np.log(a),np.log(b),n))
 def sym(x,z,y):
  return np.moveaxis(np.array([[x,z],[z,y]]),-1,0)
 def rot(u):
  o=1/np.hypot(u,1)
  return np.moveaxis(np.array([[o,-u*o],[u*o,o]]),-1,0)
 def mul(X,M):
  return X@M@np.swapaxes(X,1,2)
 def diag(x,y):return sym(x,0*x,y)
 def pow(M,t):
  d,U=np.linalg.eigh(M)
  return mul(U,diag(d[:,0]**t,d[:,1]**t))
 r=logu(.001,.999)
 t=r**((s-1)/2+ran.uniform(0,1,n))
 v=logu(1,10)/np.sqrt(t);u=t*v;o=np.ones(n)
 G=mul(rot(u),diag(o,r))
 J=rot(u)@diag(o,r**((s-1)/2))@rot(-v)
 C=G@J;a=J[:,0,0];b=-J[:,1,0];c=J[:,0,1];d=J[:,1,1]
 X=C[:,0,0]/a;Y=C[:,1,0]/b;U=C[:,0,1]/c;V=C[:,1,1]/d
 k=b/a;l=c/d
 AL=a*a/X**(s-1);BE=b*b/Y**(s-1);XI=c*c/U**(s-1);ET=d*d/V**(s-1)

 a_s=s-1
 if mode==1:
  L=logu(.0001,1000)
  K=np.stack([G[:,0,1],G[:,0,1]*L],axis=1)
  A=np.stack([G[:,0,0],G[:,0,0]*L],axis=1)
  B=np.stack([G[:,1,1],G[:,1,1]*L],axis=1)
 else:
  A=np.stack([logu(.003,100),logu(.003,100)],axis=1)
  B=np.stack([logu(.003,100),logu(.003,100)],axis=1)
  K=np.sqrt(A*B)*ran.uniform(.002,.9999,(n,2))
 low=K*0;high=(AL/BE)[:,None]**(1/(2+a_s))*A**(a_s/(2+a_s))*K**(2/(2+a_s))
 for _ in range(53):
  D=(low+high)/2
  P=A-K**2/(B+D)
  need=AL[:,None]*P**a_s*(K/(B+D))**2>BE[:,None]*D**a_s
  low=np.where(need,D,low)
  high=np.where(need,high,D)
 def df(x,y):
  return np.where(x==y,a_s*x**(a_s-1),(x**a_s-y**a_s)/(x-y))
 def delta(m):
  return df(m[:,0],m[:,1])
 L=K/(B+D);M=A+K/l[:,None];N=B+l[:,None]*K
 z=np.stack([np.stack([A,K],axis=-1),np.stack([K,B],axis=-1)],axis=-2)
 eig,O=np.linalg.eigh(z)
 dP=AL*delta(P)
 d2=BE*((D[:,0]**a_s/(B[:,1]+D[:,1]))+(D[:,1]**a_s/(B[:,0]+D[:,0])))
 ll=L[:,0]*L[:,1]
 h=np.zeros((n,3,3))
 for i in range(2):
  for j in range(2):
   w=O[:,0,:,i]*O[:,1,:,j]
   h[:,:2,:2]+=df(eig[:,0,i],eig[:,1,j])[:,None,None]*(w[:,:,None]*w[:,None,:])
 h[:,0,0]-=XI*delta(M)
 h[:,1,1]-=ET*delta(N)
 h[:,2,2]+=BE*delta(D)
 h[:,1:,1:]+=d2[:,None,None]
 v0=np.stack([o,ll,ll],axis=-1)
 h-=dP[:,None,None]*(v0[:,:,None]*v0[:,None,:])
 vals=np.linalg.eigvalsh(h)
 ratio=vals[:,0]/np.max(abs(vals),axis=1)
 print(s,mode,np.sum((ratio<-1.e-7)),(vals[:,0]<-1.e-8).sum(),np.min(ratio),flush=True)
 i=ratio.argmin()
 if vals[i,0]<-1e-9:
  print(' ',[j[i].round(5).tolist() for j in [r,t,u,v,k,l,A,B,K,D]],'H',h[i].round(4).flatten(),flush=True)
if __name__=='__main__':
 for s in [1.02,1.18,1.35,1.5,1.84,1.98]:
  test(9000,s,15,0);test(4000,s,10,1)
