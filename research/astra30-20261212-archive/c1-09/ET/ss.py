import numpy as np
import os
S=np.fromfile('S6.dat',dtype=np.uint16).reshape(-1,6,2)
X=S[:,:,0];U=S[:,:,1]
W=np.load('rich.npy')
mask=np.all(W[X]>0,axis=1)
N=np.load('five_need.npy')
if __name__=='__main__':
 print('mask',mask.sum(),'need',np.sum(N[X].all(axis=1)))
 for tag in ['fast','richc','c5']:
  g=np.load(tag+'g.npy')
  t=g[X].sum(1)
  print(tag,'mask zero',abs(t[mask]).max(),'min',t.min(),'bad',sum(t< -1.e-9), 'nearly',sum(t<1.e-3)-sum(mask),flush=True)
  ids=np.argsort(t)[:6];print(X[ids])
  print('bad subcards',len(np.unique(X[t< -1.e-8])),len(np.unique(X[(t< -1.e-8)[:,None]&(g[X]< -1.e-8)])))
