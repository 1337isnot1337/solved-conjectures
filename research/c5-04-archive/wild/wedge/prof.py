import itertools as it, numpy as np, os, math
from collections import Counter
from functools import cache
cycles=[[16],[4,12],[12,4],[6,10],[10,6],[8,8],[4,4,8],[8,4,4],[4,6,6],[6,4,6],[4,4,4,4]]
types=[(a,b,c,d,e)for a,b,c,d,e in it.product(range(2),range(2),range(2),range(4),range(2))if a+b<2 and a+c*2+d<=3 and b+e*2+d<=3]
types.sort(key=sum)
indices={r:i for i,r in enumerate(types)}
ii=[[3,4],[3,3],[2,4],[2,3],[1,3],[1,2],[0,4],[0,3]]
def code(i,j):
 return indices[tuple((i==k)+(j==k)for k in range(5))]
ids=[code(*u)for u in ii]
good={int(r)for r in open('../ext/cases/k16/rainbow-six/winning_profiles.inc').read().replace(',',' ').split()}
bad=[i for i,t in enumerate(types)if sum(t)>=2 and i not in ids]
def profiles():
 singles=[next(j for j,t in enumerate(types)if sum(t)==1 and t[i])for i in range(5)]
 n=len(types)
 def recur(k,occupied,target,cnt):
  if k==5:
   if occupied+sum(target)>15:return
   col=[0]*6
   col[0]=15-occupied-sum(target)
   for i,v in zip(singles,target):col[i]=v
   yield col+cnt
   return
  t=types[k]
  for j in range(min(c//v for c,v in zip(target,t)if v)+1):
   yield from recur(k-1,occupied+j,[c-j*v for c,v in zip(target,t)],[j]+cnt)
 return np.array(list(recur(n-1,0,[3,3,3,9,3],[])),np.int16)
def success(P):
 g=P[:,ids]
 h=g[:,4:].sum(axis=1)
 j=g[:,1:3].sum(axis=1)
 codes=g@np.power(5,np.arange(8))
 return (P[:,bad].sum(axis=1)==0)&((h+3*j<4)|np.isin(codes,list(good))|((h==2)&(j==1))|((h==0)&(j==2)))
def counts(parts):
 f,g=[],[]
 a=0
 for v in parts:
  f.extend((a+k,a+k+1) for k in range(0,v,2))
  g.extend((a+k+1,a+(k+2)%v)for k in range(0,v,2))
  a+=v
 def incidence(m):
  d=np.zeros((len(M),5),np.int16)
  for i,j in m:
   u=M[:,i];v=M[:,j]
   if i*j==0:
    d[:,0]+=(u+v==4);d[:,1]+=(u+v==5)
   else:
    d[:,2]+=(u==1)&(v==1);d[:,3]+=u+v==3;d[:,4]+=(u==2)&(v==2)
  k=d@np.array([1,2,4,8,32])
  lut=np.zeros(64,np.int16)
  for r,i in indices.items():lut[np.array(r)@np.array([1,2,4,8,32])]=i
  assert np.all(np.array(types)[lut[k]]==d)
  return lut[k]
 p,q=incidence(f),incidence(g)
 return np.bincount(np.minimum(p,q)*len(types)+np.maximum(p,q),minlength=len(types)**2).reshape(len(types),len(types))
if __name__=='__main__':
 P=profiles()
 print('profiles',len(P),len(types),np.sum(success(P)),flush=True)
 ordinals=range(1,16)
 M=np.zeros((100100,16),np.int8); M[:,0]=3
 i=0
 for a in it.combinations(ordinals,3):
  for b in it.combinations(sorted(set(ordinals)-set(a)),3):
   M[i,list(a)]=1;M[i,list(b)]=2;i+=1
 k=np.stack([counts(t)for t in cycles])
 np.savez('pr',P=P,K=k)
 print('done',k.shape,flush=True)

