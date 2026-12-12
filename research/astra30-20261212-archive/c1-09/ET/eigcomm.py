import numpy as np,json
Gs=json.load(open('all12.json'))
for G in Gs[-2:]:
 A=np.array([np.equal(G,i)/2 for i in range(6)])
 p=np.array([2,3,5,8,13,21],dtype=float)
 e,U=np.linalg.eigh(np.tensordot(p,A,axes=1))
 Q=U.T@A@U
 print(np.round(Q.diagonal(axis1=1,axis2=2).T,4))
