from rd import *
bits=np.array([[z>>j&1 for j in range(4)]for z in range(16)])
allc=[(a,b,c) for a in (0,1)for b in (0,1)for c in (0,1)]
def moments(v):
 P=clsdata().reshape(-1,6);w=np.repeat(v/20,20)
 for c in allc:
  ii=(P[:,:3]==c).all(axis=1);p=w[ii]
  mass=p.sum();p=p/mass
  a=np.eye(16)[P[ii,3:]].sum(axis=1)
  mu=p@a/3
  J=np.diag(mu)
  W=((a.T*p)@a)/6-J/2
  L=(W+0.25*(W-J)-np.outer(mu,mu))*84**2
  U=((2*W+J)/3-np.outer(mu,mu))*84**2
  yield c,mass,mu*84,L,U,W*84**2
def inspect(v):
 for c,p,mu,L,U,W in moments(v):
  if c[0]<c[1]:continue
  h=(bits.sum(axis=1)>0).astype(float)
  d=bits.sum(axis=1)-h
  res=bits.T@L@bits
  a=np.linalg.eigh(res)[0]
  bst=np.linalg.eigvalsh(L)
  print(c,np.round(a,3),round(bst[-1],3),'needed',round(L[0,0],3),'covraw',np.round(-L[0]@bits,2),'bound L var',round(d@U@d,1),'diagU',np.round(np.diag(bits.T@U@bits),1))
if __name__=='__main__':inspect(np.load('shift0.035.npy')[N:])

