from wperm import *
from sdp5 import *
# canonical 5-orbit lookup
L=6**np.arange(9,-1,-1,dtype=np.int32)
def lookup():
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
 D=np.full(6**10,-1,dtype=np.int16)
 for p,a,e in sym(5):
  D[np.take(a,Z[:,e])@L]=np.arange(len(Z))
 return D
def hist(G,D):
 n=len(G)
 R=np.indices([n]*5).reshape(5,-1)
 C=np.array(G);J=np.array([C[R[i],R[j]]for j in range(5)for i in range(j)])
 h=D[L@J];assert h.min()>=0
 return np.bincount(h,minlength=6222)
if __name__=='__main__':
 D=lookup()
 T=np.load('W12.npy')
 R=hist(Wtypes[-1],D)
 print('variant differs',sum(T!=R),'missing',sum((T==0)&(R>0)),'cost',np.load('c5g.npy')@R)
 np.save('W12b',R)
