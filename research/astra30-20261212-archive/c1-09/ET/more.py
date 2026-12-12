from qproj import *
import sys
X=np.load(sys.argv[1]+'.npy')
R=A[:,X>0].toarray();J=np.flatnonzero(np.any(R,axis=1));R=R[J]
H=la.null_space(R)
C=M[:,X>0]@H
col=0;Z=[]
for i,T in enumerate(blocks(M@X)):
 p=la.null_space(T)
 L=C[col:col+T.size,:].copy().T.reshape((-1,len(p),len(p)))
 Q=p.T@L@p
 F=la.orth(np.column_stack([T]+list(L)))
 print(i,len(p)-p.shape[1],'expanded',F.shape[1],'res',la.norm(Q).round(7) if hasattr(la.norm(Q),'round') else round(la.norm(Q),7),round(la.norm(p.T@L),7),flush=True)
 Z.append(Q.reshape(len(L),-1).T)
 col+=T.size
print(la.svdvals(np.vstack(Z)))
