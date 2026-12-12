from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from functools import lru_cache
from time import time
import math,sys
import numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
C=range(6); G=list(permutations(C))
structures=[
 ('iso',(0,1),lambda i,j:0 not in (i,j)),
 ('tri',(0,),lambda i,j:(i<3)==(j<3)),
 ('arm',(0,1,3),lambda i,j:0 in (i,j) or min(i,j)>=3),
 ('four',(0,2),lambda i,j:min(i,j)<2)]
def specs():
 for name,roots,allowed in structures:
  T=[(a,b) for a,b in product(C,repeat=2) if a==b or allowed(a,b)]
  aut=[p for p in G if all((p[a],p[b])in T for a,b in T)]
  for h in roots:yield name,h,T,[p for p in aut if p[h]==h]
def ix(i,j):
 a,b=sorted((i,j));return b*(b-1)//2+a
def recolor(z):
 d={};return tuple(d.setdefault(t,len(d))for t in z)
def mapping(p):return tuple(ix(p[i],p[j]) for j in range(1,len(p)) for i in range(j))
maps4=[mapping(p)for p in permutations(range(4))]
maps2=[mapping(p)for p in permutations(range(4)) if max(p[:2])==1]
def act(z,m):return recolor(z[i] for i in m)
def unmark(z):return min(act(z,m)for m in maps4)
@lru_cache(None)
def mark(z):return min(act(z,m)for m in maps2)
def roots(z):return Counter(mark(act(z,m))for m in maps4)
def leaf(z,c):
 return min(recolor([z[i] for i in m]+[c])for m in maps4 if m[0]in (0,1,3) and m[1]in (0,1,3) and m[3]in (0,1,3))
def mat(d,n):
 rows=[];cols=[];data=[]
 for k,m in enumerate(d.values()):
  for i,v in m.items():
   if v:rows.append(k);cols.append(i);data.append(v)
 return sp.csr_matrix((data,(rows,cols)),shape=(len(d),n))
def build():
 cards=[];rows=defaultdict(Counter);load=defaultdict(list)
 for u,(name,h,T,aut)in enumerate(specs()):
  t=len(T);ixx={g:i for i,g in enumerate(T)}
  seen=set();indices=[];dim=[];mult=[];start=len(load)
  for i,j,c in product(range(t),range(t),C):
   if (i,j,c)in seen:continue
   a,b=T[i];e,f=T[j]
   mm=mark(recolor((h,a,b,e,f,c)))
   orbit=set()
   for p in aut:
    x,y=p[a],p[b];v,w=p[e],p[f];l=p[c]
    for s,r in [((x,y),(v,w)),((y,x),(w,v))]:
     z=ixx[s];k=ixx[r]
     orbit.add((z,k,l));orbit.add((k,z,l))
   seen.update(orbit);k=build.k;build.k+=1
   load[mm].append(k)
   for i1,j1,c1 in orbit:
    indices.append(i1*t+j1);dim.append(k);mult.append(1/len(orbit))
    for l,col in enumerate((*T[j1],c1)):
     rows[u,i1,l,col][k]+=6/len(orbit)
     for b1 in C:rows[u,i1,l,b1][k]-=1/len(orbit)
  cards.append((name,h,T,indices,dim,mult))
  print(name,h,'n',build.k,'r',len(rows),flush=True)
 n=build.k
 A=mat(rows,n);A.data[np.abs(A.data)<1.e-9]=0;A.eliminate_zeros()
 A=A[np.diff(A.indptr)>0]
 M=sorted(load)
 D=sp.csr_matrix(([1]*n,([i for i,m in enumerate(M)for _ in load[m]],[j for m in M for j in load[m]])),shape=(len(M),n))
 Q=sorted(set(unmark(m)for m in M))
 F=np.array([[roots(q)[m]for q in Q]for m in M])
 assert all(F.sum(axis=0)==24)
 B=sp.csr_matrix(F/24.)
 V=[]
 for name,h,T,ii,jj,cc in cards:
  V.append((name,h,T,sp.csr_matrix((cc,(ii,jj)),shape=(len(T)**2,n))))
 return A,D,B,V,Q
build.k=0
def k5(Q):
 Z=np.fromfile('O5.dat',np.uint8).reshape(-1,10).astype(int)
 R=range(5);n=len(Z)
 A=defaultdict(Counter);M=np.zeros((len(Q),n))
 @lru_cache(None)
 def fc(z):
  return [leaf(z,c)for c in C]
 for k,r in enumerate(Z.tolist()):
  for v in R:
   X=[i for i in R if i!=v]
   t=tuple(r[j] for j in mapping(X))
   M[Q.index(unmark(t)),k]+=.2
   for i in X:
    o=[i]+[z for z in X if z!=i]
    q=fc(tuple(r[j]for j in mapping(o)))
    A[q[r[ix(i,v)]]][k]+=6
    for l in q:A[l][k]-=1
 return mat(A,n),sp.csr_matrix(M)
def create(level=5):
 build.k=0
 A,D,B,V,Q=build();n=A.shape[1]
 if level==5:H,E=k5(Q)
 else:E=sp.eye(B.shape[1]);H=sp.csr_matrix((0,E.shape[1]))
 F=sp.bmat([[A,None],[D,-B@E],[None,H]],format='csr')
 F=sp.vstack([F,sp.csr_matrix(np.r_[np.ones(n),np.zeros(E.shape[1])])],format='csr')
 b=np.zeros(F.shape[0]);b[-1]=1.
 print('matrix',F.shape,F.nnz,'labels',D.shape,'roots',B.shape,flush=True)
 return F,b,n,V,E,Q
if __name__=='__main__':
 import pickle
 start=time();s=create();pickle.dump(s,open('labels.pkl','wb'));print('done',time()-start,flush=True)

