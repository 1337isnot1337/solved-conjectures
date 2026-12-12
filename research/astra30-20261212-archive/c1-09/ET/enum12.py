from small import *
import numpy as np
from math import factorial
from itertools import combinations_with_replacement
D=np.load('lookup.npy',mmap_mode='r')
V=range(12);C=range(6)
L=6**np.arange(9,-1,-1,dtype=np.int32)
tups=list(combinations_with_replacement(V,5))
R=np.array(tups).T
WT=np.array([120//np.prod([factorial(t.count(c))for c in set(t)])for t in tups],dtype=np.int64)
def density(G):
 J=np.array([G[R[i],R[j]]for j in range(5)for i in range(j)])
 h=D[L@J];assert h.min()>=0
 return np.bincount(h,weights=WT,minlength=6222).astype(np.int64)
T={}
X=np.load('W6.npy')*32
start=time()
for c in [0,3]:
 S,f=build(pre=12)
 word=[c]+[a for a in C for _ in range(2-(a==c))]
 for i,a in enumerate(word):S.add_clause([f(0,i,a)])
 for j in range(1,11):
  if word[j]!=word[j+1]:continue
  pref=[]
  for i in list(range(1,j))+list(range(j+2,12)):
   for a,b in combinations(C,2):S.add_clause(pref+[-f(i,j,b),-f(i,j+1,a)])
   q=S.nof_vars()+1
   for a in C:S.add_clause(pref+[-f(i,j,a),-f(i,j+1,a),q])
   pref=[-q]
 k=0
 while S.solve():
  m=set(S.get_model())
  G=np.array([[next(a for a in C if f(i,j,a)in m) for j in V]for i in V])
  S.add_clause([-f(i,j,int(G[i,j]))for i in V for j in range(i,12)])
  Y=density(G);k+=1
  if Y.tobytes() not in T:
   T[Y.tobytes()]=G.tolist()
   X+=Y;np.save('all12',X);json.dump(list(T.values()),open('all12.json','w'))
   print(c,k,len(T),sum(X>0),round(time()-start,2),flush=True)
  if k%1000==0:print('running',k,flush=True)
  if k>=100000:break
 print('done',c,k,len(T),sum(X>0),round(time()-start,2),flush=True)
 S.delete()
