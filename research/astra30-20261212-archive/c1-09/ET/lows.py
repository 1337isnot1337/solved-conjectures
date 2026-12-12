import numpy as np
S=np.fromfile('S6.dat',dtype=np.uint16).reshape(-1,6,2)
X=S[:,:,0];U=S[:,:,1]
C=np.fromfile('support.dat',dtype=np.int32).reshape(-1,len(X))
Z=C[5]+C[6]>0
for tag in ['cs20123','cmpsg']:
 g=np.load(tag+'.npy')
 h=g[X].sum(1)
 print(tag, sum(Z),sum(h< -1e-7),min(h),max(abs(h[Z])), sum(h<1.e-4),np.percentile(h[~Z],[.1,1,10]))
 for z in np.argsort(h)[:4]:print(X[z],np.round(g[X[z]],4))
