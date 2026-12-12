from b9 import *
import json
X=arrays(9)
W=np.load('dual9.npy')
tables=[]
def take(i):
 global W
 v=W[:i];W=W[i:]
 return v
def s(d):return ''.join(map(str,d))
def pack(t):
 D,P=obs(X,t,red)
 Q,a=redmat(X,t,red)
 R=Counter()
 for i,f in enumerate(D):
  if P[i].nnz:R[f[:-1]]+=1
 k={}
 # If the class is absent in P, the row 6p_f - nf p_h is still counted unless nf=0 or the prefix is absent.
 for i,f in enumerate(D):
  if R[f[:-1]]==0:continue
  if R[f[:-1]]==1 and P[i].nnz and len({red(f[:-1]+(h,))for h in range(6)})==1:continue
  k[f]=i
 assert len(k)==a.shape[0],(len(k),a.shape[0])
 w=dict(zip(k,take(len(k))))
 values={}
 for q in D:
  v=6*w.get(q,0)-sum(w.get(red(q[:-1]+(h,)),0)for h in range(6))
  if v:values[s(q)]=int(v)*len(orbit(t))
 if values:
  print(t,len(values),flush=True)
  tables.append([s(t),values])
for t in [(0,1,3,4,2),(0,1,3,4,5),(0,1,3,4,7),(0,),(3,)]:pack(t)
D,T=obs(X,(0,1,3),sym3);D2,T2=obs(X,(3,5,8),sym3)
J=T*len(orbit((3,5,8)))-T2*len(orbit((0,1,3)));J=J.tocsr();J.eliminate_zeros()
use=[p for p,row in zip(D,J)if row.nnz]
print('J',len(use),normrows(J).shape)
wc=dict(zip(use,take(len(use))))
tweights={s(f):int(w)*len(orbit((3,5,8)))*len(orbit((0,1,3)))for f,w in wc.items() if w}
for t in [(3,5,8,0),(3,5,8,1),(3,5,8,4),(3,5,8,6)]:pack(t)
for t in combinations(range(9),3):
 if t==min(orbit(t)) and abs(np.linalg.det(V[list(t)]))>.5:pack(t)
assert not len(W)
import math,functools
u=[v for p,W in tables for v in W.values()]+list(tweights.values())
g=functools.reduce(math.gcd,u)
print('gcd',g,max(u),min(u))
for d in [w for t,w in tables]+[tweights]:
 for k in d:d[k]//=g
json.dump(dict(balanced=dict(tables),triangles=tweights),open("signed-weights.json","w"),indent=2)
print('triangles',tweights)
