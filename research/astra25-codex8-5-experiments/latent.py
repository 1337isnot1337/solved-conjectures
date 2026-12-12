from mix import *
L=np.array([[0,0],[1,0],[0,1]],dtype=np.int64)
D=np.array([[0,0],[1,0],[0,0]],dtype=np.int64)
Z=np.zeros((3,2),dtype=np.int64)
J=np.array([[0,0],[0,1],[-1,0]],dtype=np.int64)
K=np.array([[1,0],[0,0],[0,0]],dtype=np.int64)
E=L-D
def inv(x):
 return np.array([pow(int(v),-1,p) if v%p else 0 for v in x],np.int64)
def rrun(mats,d=3,m=None,show=False):
 k=len(mats)
 from math import comb
 if not m:m=3*(2*k+1)*(comb(d+k+2,d)-1)+60
 u,v,S=rng.integers(0,p,(3,m,2),dtype=np.int64)
 iv=inv(S[:,0]*v[:,1]-S[:,1]*v[:,0])
 mask=(iv*(S[:,0]))!=0
 def coef(mat):
  d0,d1,d2=(S@mat.T%p).T
  z=(S[:,0]*(d2-d0*u[:,1])-S[:,1]*(d1-d0*u[:,0]))%p*iv%p
  dx=(d0*v[:,1]-z*S[:,1])%p*iv%p
  dy=(z*S[:,0]-d0*v[:,0])%p*iv%p
  return np.stack([((d1-d0*u[:,0]-v[:,0]*z)*inv(S[:,0])-dx*u[:,0]-dy*u[:,1]-d0)%p,dx,dy],axis=-1)
 da=np.stack([coef(q) for q in mats],axis=1)
 A0=rng.integers(0,p,(m,k,3))
 def M(t):
  t=np.asarray(t)
  U=(u-t*v-((t*t)%p*((p+1)//2)%p)*S)%p
  V=(v+t*S)%p
  X=np.stack([(U-V+S)%p,U,(U+V+S)%p],axis=1)
  A=(A0+t[...,None]*da)%p
  Z=(A[:,:,0][:,None,:]+np.einsum('nij,nkj->nik',X,A[:,:,1:]))%p
  n=np.hstack([-A[:,:,1:].reshape(m,2*k),np.ones((m,1),np.int64)])
  return features(np.concatenate([X,Z],axis=2),n,d)
 A,cols=M(0);B,_=M(1);t=rng.integers(2,p,(m,1));C,_=M(t)
 H=(C-A)-t*(B-A)
 out=kernel(H[mask],cols,3,show)
 def residual(f):
  # remove cubic radial directions
  h=dict(f)
  for i in range(3):
   for j in range(k):
    for mon in cq(range(k+2),2):
     val=f.get((i,2*j,(0,*mon)),0)
     for w,idx in ((2*j,0),(2*j+1,1),(2*k,j+2)):
      key=(i,w,tuple(sorted((idx,*mon))))
      h[key]=(h.get(key,0)-val)%p
  return {c:v for c,v in h.items() if v%p and len(c[2])>=3}
 hits=[(f,residual(f)) for f in out if residual(f)]
 print('nonradial',len(hits),flush=True)
 for h in hits[:1]:print(h,flush=True)
 return hits
if __name__=='__main__':
 for case in [[L,Z],[D,E],[K,D],[K,L],[D,J],[D,Z],[L,J],[D,np.array([[1,0],[2,4],[3,1]],dtype=np.int64)]]:
  print([q.tolist() for q in case],flush=True)
  rrun(case)
