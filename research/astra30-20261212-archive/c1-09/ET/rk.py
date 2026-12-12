from qproj import *
import sys
X=np.load(sys.argv[1]+'.npy')
print('support size',sum(X>0),'number',sum(X)//(12**5),'Ax=',max(abs(A@X)))
L=A[:,X>0].toarray();J=np.flatnonzero(np.any(L,axis=1));L=L[J]
E=la.svdvals(L)
print('A',L.shape,sum(E>1.e-7),sum(X>0)-sum(E>1.e-7))
for i,H in enumerate(blocks(M@X)):
 e=la.eigvalsh(H)
 print(i,round(np.sum(H)/np.sum(X),4),sum(e>.1e-6),sum(e<-1e-5),sum(np.diag(H)>0))
