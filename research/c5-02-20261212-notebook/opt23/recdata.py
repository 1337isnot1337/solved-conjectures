import pickle
import numpy as np
import scipy.sparse as sp
from palette import *
from collections import defaultdict,Counter
D0=np.load('rec-cert.npz')
d,g=D0['d'],D0['g']
print('min',min(d),max(d))
ineq,pdata,n,capt,sc,hz=pickle.load(open('rec-mat','rb'))
print('linear rows',n,'added',len(capt))
sizes=[np.count_nonzero(np.asarray(a.multiply(a).sum(1)).ravel()>1e-24) for a in ineq]
print('active only',[(j,k,sum(g[k:k+sz]<0)) for j,(k,sz) in enumerate(zip(np.cumsum([0]+sizes[:-1]),sizes)) if np.any(g[k:k+sz]<0)])
assert len(capt)==sizes[-1]
lab=[None]*n
lab[:D]=[('nonneg',i) for i in range(D)]
k=sum(sizes[:138])
lab[k:k+3]=[('second',i) for i in range(3)]
lab[k+3:k+179]=[('fourth',i,j) for i in range(11) for j in range(10,26)]
keys=[]
for r in range(5):
 for key,ids in rooted(r):keys.append((r,key))
print('keys',keys)
for i,rec in enumerate(capt):
 t,*rest=rec
 if t=='cut':
  n0,key,u,s=rest
  r,k0=keys[n0]
  assert k0==key
  lab[n-len(capt)+i]=('cut',r,k0,u,s)
  print(i,round(g[n-len(capt)+i]*1e9,3),t,r,k0, int(np.sum(s==0)))
 else:
  lab[n-len(capt)+i]=rec
  print(i,round(g[n-len(capt)+i]*1e9,3),t,rec[1:3])
blocks=defaultdict(list)
def put(desc,n,u):
 f=sc[n][len(blocks[n])]
 blocks[n].append((desc,u,f))
for r in (0,2,4):
 for key,ids in rooted(r):
  for n0,u,a in gram(r,(N-r)//2,ids):put(('core',r,key),n0,u)
for r in (0,2):
 for key,ids in rooted(r):
  for n0,u,a in gram(r,(N-r)//2-1,ids):
   for label in (1,0,2,3,4):put(('local',r,key,label),n0,u)
for r in (1,3):
 for key,ids in rooted(r):
  for n0,u,a in gram(r,(N-r-1)//2,ids):
   for j in range(r):
    put(('degree',r,key,j,1),n0,u)
    put(('degree',r,key,j,0),n0,u)
   for j in range(3):put(('class',r,key,j),n0,u)
for m,ls in pdata.items():
 assert len(blocks[m])==len(ls)
k=n
for m,l in blocks.items():
 for desc,u,f in l:
  if np.max(abs(g[k:k+m*m]))>1.e-17:print(desc,m, np.max(abs(g[k:k+m*m])))
  k+=m*m
assert len(g)==k
assert np.all([lab[i] is not None for i in np.nonzero(g[:n]<0)[0]])
pickle.dump((lab,blocks,n,hz),open('source-mat','wb'))
print('ok')
