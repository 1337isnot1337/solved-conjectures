from sqa import *
from scipy.spatial import HalfspaceIntersection
f=Group()
L=f.L[:-3,:9]
a=np.r_[1.,[1.4]*4,[.64]*4]
print(L.shape,(L@a).min(),flush=True)
M=HalfspaceIntersection(-np.c_[L[:,1:],L[:,0]],a[1:]).intersections
M=np.unique(M.round(9),axis=0)
print(M.shape,flush=True)
np.save('v0.npy',np.c_[np.ones(len(M)),M])
