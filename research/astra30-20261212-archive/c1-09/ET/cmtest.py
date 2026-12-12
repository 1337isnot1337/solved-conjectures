from comm5 import *
from sdp5 import blocks
from danger5 import la
E,C,cls=matrices()
B=sp.vstack([E,C]).tocsr()
v=np.ones(B.shape[1])
for i in range(20):
 A=B[:,v==1]
 K=((A>0).getnnz(1)==0)|((A<0).getnnz(1)==0)
 m=(B[K].getnnz(0)==0)
 print(i,sum(v),sum(m& (v==1)),flush=True)
 if (m*v==v).all():break
 v*=m
L=np.load('five_need.npy')
print('required missing',sum(L&(v==0)))
X=np.load('plus.npy')
print('W support',sum((X>0)&(v==1)))
for w in ['W6','W12','W18','all12']:
 Z=np.load(w+'.npy')
 print(w,[np.linalg.norm((C@Z)[cls==k]) for k in range(4)])
