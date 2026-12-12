from fan import *
rays=np.loadtxt('rays.txt',int)
for z in rays:
 f=getcost(z)
 p=np.r_[z[4:7],z[1:4],z[7:]]
 need=np.max(f-p[:,None],axis=0)
 q=np.maximum(0,need[6:])
 if np.sum(q)>sum(p[6:]):
  print('excess',z,p,need,q);break
else:print('all ok')
