import numpy as np,json,itertools,sys
from math import factorial
D=np.load('lookup.npy')
L=6**np.arange(9,-1,-1,dtype=np.int32)
R=np.array(list(itertools.combinations_with_replacement(range(18),5))).T
WT=np.ones(R.shape[1],dtype=np.int64)*120; m=np.ones(R.shape[1],dtype=np.int64)
for i in range(1,5):
 m=np.where(R[i]==R[i-1],m+1,1);WT//=m
def density(G):
 J=np.array([G[R[i],R[j]]for j in range(5)for i in range(j)])
 h=D[L@J];assert h.min()>=0
 return np.bincount(h,weights=WT,minlength=6222).astype(np.int64)
W=np.load('rich.npy')
for k,G in json.load(open('samples18.json')).items():
 T=density(np.array(G));print(k,T.sum(),sum(T>0),sum((T>0)&(W==0)))
 print(np.flatnonzero((T>0)&(W==0)).tolist())
 print(np.load('fastg.npy')@T/T.sum(), np.load('richcg.npy')@T/T.sum())
 np.save('W18',T)
