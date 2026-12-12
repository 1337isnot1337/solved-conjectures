import numpy as np
X=np.fromfile('S6.dat',dtype=np.uint16).reshape(-1,6,2)[:,:,0]
J=np.fromfile('support.dat',dtype=np.int32).reshape(-1,len(X))
K=np.load('W12.npy')
P=np.bincount(X.ravel(),weights=np.repeat(J[5]+J[6],6),minlength=len(K))
print(int(sum(P>0)),sum(K>0),sum((K>0)&(P==0)))
np.save('TW',P)
