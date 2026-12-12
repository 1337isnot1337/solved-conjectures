from lamarg import *
def mk(k):
 v=np.ones(len(I))
 for j in range(k):v*=E(j,(j+1)%k)[I]
 return markmat(np.zeros(len(I),int),I,v).toarray()[0]
def spec(f,pa=.29):
 import spec23
 x=np.load(f)
 v,m=spec23.audit(x[:-DY]); y=x[-DY:]
 q=y.sum()
 L=np.array([0,0]+[mk(k)@y/pa**k-q for k in range(2,6)])
 print('q',q,'L',L.round(6))
 for tag,M,t in [('y',L,None),('u',v[:6]-L,v[6]),('sdp',L+v[1:7],-v[7])]:
  R=M[[[2,3,4],[3,4,5]]]
  print(tag,np.linalg.eigvalsh(R[:,:2]),'need',R[:,-1]@np.linalg.solve(R[:,:2],R[:,-1]),t)
if __name__=='__main__':
 import sys
 for f in sys.argv[1:]:spec(f)
