from alt import np,power
def test(n,d,r):
 R=np.random.default_rng(100)
 def rand():
  X=R.normal(size=(n,d,d))
  return X@X.swapaxes(1,2),np.exp(R.uniform(-5,5,(n,d)))+np.arange(d)*.00001
 B,v=rand();e,U=np.linalg.eigh(B);B=(U*v[:,None,:])@U.swapaxes(1,2)
 w=power(B,.5)
 Br=power(B,r)
 A,x=rand()
 C=(w*x[:,None,:])@w
 t,W=np.linalg.eigh(C);V=w@W
 t1,t2=t[:,:,None],t[:,None,:]
 def diff(t1,t2,p):
  with np.errstate(divide='ignore',invalid='ignore'):
   return np.where(abs(t1-t2)<1e-12,p*(.5*(t1+t2))**(p-1),(t1**p-t2**p)/(t1-t2))
 K=diff(t1,t2,r-1)*r
 x1=x[:,:,:,None] if x.ndim==3 else x[:,:,None,None];x2=x[:,None,:,None];x3=x[:,None,None,:]
 a=diff(x1,x2,r);b=diff(x2,x3,r)
 with np.errstate(divide='ignore',invalid='ignore'):
  J=np.where(x1==x3,np.where(x1==x2,r*(r-1)/2*x1**(r-2),(r*x1**(r-1)-a)/(x1-x2)),(a-b)/(x1-x3))
 H=np.zeros((d,d,d,d))
 T=np.zeros((n,d,d,d,d))
 for j in range(d):
  T[:,:,j,j,:]=2*Br*J[:,:,j,:]
 P=np.einsum('nai,nbj->nabij',V,V).reshape(n,d*d,d*d)
 T=T.reshape(n,d*d,d*d)-(P*K.reshape(n,1,d*d))@P.swapaxes(1,2)
 E=np.array([np.eye(d)[i][:,None]*np.eye(d)[j][None,:] for i in range(d) for j in range(i,d)])
 E=(E+E.swapaxes(1,2)).reshape(-1,d*d)
 M=E@T@E.T
 D=np.diagonal(M,axis1=1,axis2=2)
 U=np.sqrt(abs(D))
 M/=U[:,None,:]*U[:,:,None]
 l=np.linalg.eigvalsh((M+M.swapaxes(1,2))*.5)
 i=l[:,0].argmin()
 print('eig',r,d,int((l[:,0]<-1.e-6).sum()),round(float(l[i,0]),8),flush=True)
 if l[i,0]<-.001 and d==2:print(x[i],B[i],M[i])
for r in [1.02,1.3,1.7,1.98]:
 for d in [2,3,5]:test(650,d,r)
