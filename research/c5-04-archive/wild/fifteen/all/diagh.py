import numpy as np
import sys
for k in sys.argv[1:]:
 z=np.load(k+'.npz')
 d=z['Y'].sum(axis=1);r=d.sum()
 hs=np.arange(16)
 X=np.column_stack((hs>0,*[(hs>>j)&1 for j in range(4)]))
 h=X[:,1:].sum(axis=1);u=(h>0).astype(float);w=h-u
 M=np.column_stack([u,h,w,*X[:,1:].T])
 a=z['Y'];b=z['R'];c=z['Z']
 gram=(2*np.diag(d)+18*b-20*a)*84/r
 print(k,r,84/r*d@M)
 print('H1',np.round(M.T@gram@M,2))
 print('Z',np.round(M.T@(c-np.outer(d,d)/r)@M*7056/r,2))
 print('W: (b, D_B? kernel per triple extra, numDis, numadj2, e)', np.array([(i,round(84*d[i]/r,3),round((gram@u)[i]*r/84/d[i]/r,3),round(20*a[i]@u/d[i],2),round(18*b[i]@u/d[i],2),round((gram@h)[i]/84/d[i]*r,3)) for i in range(16)if d[i]>1.e-6]))

