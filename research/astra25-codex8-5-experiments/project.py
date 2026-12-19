from mix import *
def inv(x):
 return np.array([pow(int(v),-1,p) if v%p else 0 for v in x],np.int64)
def rrun(mat,d=3,m=430,show=True):
 u,v,S=rng.integers(0,p,(3,m,2),dtype=np.int64)
 d0,d1,d2=(S@np.array(mat,dtype=np.int64).T%p).T
 # M=[[0,S],[S, US+SU+VV+SS]]; D0=S.dx. V.dx = det(S,D-d0U)/det(S,V); dx fixed.
 iv=inv(S[:,0]*v[:,1]-S[:,1]*v[:,0])
 z=(S[:,0]*(d2-d0*u[:,1])-S[:,1]*(d1-d0*u[:,0]))%p*iv%p
 dx=(d0*v[:,1]-z*S[:,1])%p*iv%p
 dy=(z*S[:,0]-d0*v[:,0])%p*iv%p
 da=np.stack([((d1-d0*u[:,0]-v[:,0]*z)*inv(S[:,0])-dx*u[:,0]-dy*u[:,1]-d0)%p,dx,dy],axis=-1)
 mask=(iv*(S[:,0]))!=0
 A0=rng.integers(0,p,(m,3))
 def M(t):
  t=np.asarray(t)
  U=(u-t*v-((t*t)%p*((p+1)//2)%p)*S)%p
  V=(v+t*S)%p
  X=np.stack([(U-V+S)%p,U,(U+V+S)%p],axis=1)
  A=(A0+t*da)%p
  Z=(A[:,0:1]+(A[:,1:2]*X[:,:,0]+A[:,2:]*X[:,:,1]))%p
  n=np.stack([-A[:,1],-A[:,2],np.ones(m,dtype=np.int64)],axis=-1)
  return features(np.concatenate([X,Z[:,:,None]],axis=2),n,d)
 A,cols=M(0);B,_=M(1);t=rng.integers(2,p,(m,1));C,_=M(t)
 D=(C-A)-t*(B-A)
 return kernel(D[mask],cols,3,show)
cases=[[[0,0],[1,0],[0,0]], [[0,0],[1,0],[0,2]],[[1,0],[0,0],[0,0]],[[1,0],[0,1],[0,0]],[[1,0],[1,2],[3,4]],[[0,0],[0,1],[0,0]],[[0,0],[0,0],[0,0]]]
if __name__=='__main__':
 for mm in cases:
  print(mm,flush=True)
  out=rrun(mm,3,320,False)
  for f in out:
   if any(f.get((i,0,(0,0,0)),0)!=f.get((i,1,(0,0,1)),0) for i in range(3)):print(f);break
