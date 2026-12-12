from commute2 import *
G=np.load('cs20123.npy')
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
B=sp.vstack(matrices()[:2],format='csr')
q=G<.99999
print('W support',sum(T),'low',sum(q),sum(q&N),np.percentile(G,[5,15,25,40,70,95]),flush=True)
def peel(q):
 for j in range(30):
  A=B[:,q];i=((A>0).getnnz(1)==0)|((A<0).getnnz(1)==0)
  nz=(B[i].getnnz(0)==0)
  if (nz*q==q).all():break
  q=q&nz
 return q
for c in [.001,.1,.5,.9,1.,1.001,1.05,1.1,1.5,2.,3.]:
 m=peel(G<c)
 print(c,sum(G<c),sum(m),sum(m&N),sum(m&T),flush=True)
