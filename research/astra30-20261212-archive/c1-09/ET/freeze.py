from peel6 import *
g=np.fromfile('union.scores')
T=np.fromfile('danger.npy',offset=128,dtype=np.int64)
y=np.fromfile('union.dat')
for c in [0,.005,.03,.15,.4,.7]:
 i,h=peel(g<c,True,False)
 P=np.unique(X[i])
 print(c,len(P),'bad parents',sum(T[P]==0),'pairs',sum((T[X[i]]==0).any(axis=1)),'six',len(i),'potential',np.sum(np.isin(X,P).all(axis=1)))
 if c==.15:
  n=np.zeros(len(T),np.int64)
  n[P]=1;np.save('core',n)
  YY=y.copy().reshape(-1,30);YY[P]=0;YY.tofile('frozen.dat')
  s=calc(YY)
  print('score',min(s),sum(s<0),np.sqrt(np.sum(np.minimum(0,s)**2)),min(s[(T[X]==0).any(axis=1)]))
