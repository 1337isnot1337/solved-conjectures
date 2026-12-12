# Orientation certificate by chamber
from unprice3 import *
P=list(I.combinations_with_replacement(range(9),2))
X=set((u,v) for u,v in P if not set(E[u])&set(E[v]))
def fan():
 J=sorted(X)
 common={}
 for line in open('rays.txt'):
  z=tuple(map(int,line.split()))
  _,c=D(z)
  common[z]=tuple((c[i][j][1]>0)-(c[i][j][1]<0) for i,j in J)
 cones=set()
 for bits in I.product((1,-1),repeat=12):
  L=tuple(z for z,r in common.items() if all(a*b>=0 for a,b in zip(bits,r)))
  if all(any(common[z][i] for z in L) for i in range(12)):cones.add(L)
 return sorted(cones)
def sym():
 return [[V.index(tuple(sorted([p[u],p[v]]))) for u,v in V] for P0 in I.permutations(range(2)) for Q in I.permutations(range(2,5)) for p in [P0+Q]]
def reduce_fan():
 G=sym()
 seen=set()
 for L in fan():
  if L in seen: continue
  for g in G: seen.add(tuple(sorted(tuple(z[k] for k in g) for z in L)))
  yield L
def lpset(L,restrict=True):
 import numpy as np
 from scipy.optimize import linprog
 n=len(P)
 N=n+9*len(L)
 mat=[];rhs=[];sign={}
 for k,z in enumerate(L):
  start=n+9*k
  _,c=D(z)
  for i,(x,y) in enumerate(P):
   m,g=c[x][y]
   if g:
    sg=int(g>0)
    assert i not in sign or sign[i]==sg
    sign[i]=sg
   a=np.zeros(N);a[i]=abs(g);a[start+x]-=1;a[start+y]-=1;mat.append(a);rhs.append(-m)
  a=np.zeros(N);a[start:start+9]=1;mat.append(a);rhs.append(sum(z[1:]))
 import scipy.sparse as sp
 def cycle(v):
  # shortest closed walk with odd number of parallel preferences; length >=3
  shortest=(9999,None)
  for src in range(9):
   dist={(src,0):(0.,[])}
   for length in range(1,12):
    nxt={}
    for (u,s),(val,hist) in dist.items():
     for w in range(9):
      idx=P.index(tuple(sorted((u,w))))
      if idx in sign:
       key=(w,s^sign[idx])
       d=val+v[idx]
       if key not in nxt or d<nxt[key][0]:nxt[key]=(d,hist+[idx])
    if length>=3 and (src,1) in nxt:shortest=min(shortest,nxt[src,1])
    dist=nxt
  return shortest
 if restrict:
  for x,y,z in I.combinations_with_replacement(range(9),3):
   seq=[P.index(t) for t in [(x,y),(y,z),(x,z)]]
   if all(i in sign for i in seq) and sum(sign[i] for i in seq)%2:
    a=np.zeros(N)
    for i in seq:a[i]-=1
    mat.append(a);rhs.append(-1)
 for step in range(61):
  r=linprog(np.r_[np.ones(n),np.zeros(N-n)],sp.csc_matrix(np.asarray(mat)),rhs,bounds=[(0,1)]*n+[(0,None)]*(N-n),options={"threads":1})
  if not r.success:return False,step,len(sign)
  t,seq=cycle(r.x[:n])
  if t>=.999999:return True,step,r.x[:n].round(4).tolist()
  a=np.zeros(N)
  for i in seq:a[i]-=1
  mat.append(a);rhs.append(-1)
 return None
if __name__=='__main__':
 L=list(reduce_fan())
 print(len(L),[len(l) for l in L],flush=True)
 for k,l in enumerate(L):
  c=lpset(l)
  print(k,sorted(set(rays.index(canon(z)) for z in l)),c[:2],flush=True)
