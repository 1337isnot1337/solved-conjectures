from psd import *
import json
def flagvec(X):
 lookup={}
 for i,g in enumerate(X):
  if len(g)<10:continue
  # Compute only for small number of flagged graphs below
 def code(o):
  if o not in lookup:
   m=rooted(o,5); lookup[o]=D[m]
  return lookup[o]
 D={g:i for i,g in enumerate(X)}
 # Enumerate sorted tuples with repetitions and use a C++ canonicalization? only 3*4368
 from itertools import combinations_with_replacement
 import math
 V=[]
 def class5(z):
  if z in lookup:return lookup[z]
  # canonical triangle, then move 2 vertices
  n=5; ts=[];cm=None
  for P in permutations(range(5),3):
   h=pts(z,idx(P))
   m=rooted(h,3)
   if cm is None or m<cm:cm=m;ts=[]
   if m==cm:
    for c in C:
     if colors(h,c)==m:
      for q in permutations(i for i in range(5) if i not in P):ts.append(colors(pts(z,idx(P+q)),c))
  ans=min(ts)
  return D[ans]
 samples=json.load(open('samples.json'))
 for g in samples:
  v=np.zeros(len(X))
  for P in combinations_with_replacement(range(len(g)),5):
   z=tuple(g[j][i] for k,i in enumerate(P) for j in P[:k])
   i=lookup.get(z)
   if i is None:i=lookup[z]=class5(z)
   m=math.prod(math.factorial(k) for k in Counter(P).values())
   v[i]+=120//m
  V.append(v)
 return np.array(V)
if __name__=='__main__':
 X,A,R,M=getbase(5)
 if Path('ww.npy').exists(): W=np.load('ww.npy')
 else:W=flagvec(X);np.save('ww.npy',W)
 stamp('A error',abs(A@W.T).max(),'K5 support',(W.sum(0)>0).sum(),[np.count_nonzero(z)for z in W])
 for k in (2,3):
  for f,B in blocks(5,k):
   z=B@W.sum(0)
   D=len(f); L,R=np.linalg.eigh(z.reshape(D,D))
   stamp(k,D,'rank',(L>1e-4).sum(),'min',L.min())
