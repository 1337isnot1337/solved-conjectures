from itertools import permutations, combinations, product
from functools import cache
from collections import defaultdict, Counter
from math import comb
from pathlib import Path
import random,pickle,numpy as np
import scipy.sparse as sp, scipy.optimize as opt
import time,sys
start=time.perf_counter()
def stamp(*s): print(round(time.perf_counter()-start,3),*s,flush=True)
C=[p+tuple(a+3 for a in p) for p in permutations(range(3))]
def pos(i,j): return j*(j-1)//2+i if i<j else i*(i-1)//2+j
def idx(P): return tuple(pos(i,j) for q,j in enumerate(P) for i in P[:q])
def pts(x,P): return tuple(x[i] for i in P)
def colors(x,c): return tuple(c[i] for i in x)
def pats(n): return [tuple(map(int,l)) for l in Path('k'+str(n)).read_text().splitlines()]
@cache
def fperms(n,fix=0):
 return [(idx(tuple(range(fix))+p),c) for p in permutations(range(fix,n)) for c in C]
@cache
def rooted(g,n,fix=0):
 return min(colors(pts(g,p),c) for p,c in fperms(n,fix))
@cache
def leaf(g,n):
 h=tuple(g[:-1])
 l=g[-1]
 best=min((colors(pts(h,p),c),c[l]) for p,c in fperms(n-1,1))
 return best
@cache
def leafcode(g,n):
 return Counter(leaf(g+(i,),n) for i in range(6))
def getbase(n):
 path=Path('b'+str(n)+'.pkl')
 if path.exists():return pickle.loads(path.read_bytes())
 X=pats(n);V=tuple(range(n))
 P=[idx((j,)+tuple(k for k in V if k!=i and k!=j))+(pos(j,i),) for i in V for j in V if i!=j]
 T=[idx(t) for t in combinations(V,3)]
 L=len(X); R={}; pats3=pats(3); p3={z:i for i,z in enumerate(pats3)}
 M=np.zeros((len(pats3),L),dtype=np.int32)
 I=[];J=[];D=[]
 for j,g in enumerate(X):
  q=Counter()
  for p in P:
   h=pts(g,p); q[leaf(h,n)]+=6; q.subtract(leafcode(h[:-1],n))
  for k,z in q.items():
   if z:
    I.append(R.setdefault(k,len(R))); J.append(j);D.append(z)
  for t in T: M[p3[rooted(pts(g,t),3)],j]+=1
 A=sp.csr_matrix((D,(I,J)),shape=(len(R),L),dtype=float)
 res=X,A,R,M; path.write_bytes(pickle.dumps(res))
 return res
def solve(c,A,U=None,verbose=False,time_limit=600):
 n=A.shape[1];eq=sp.vstack([A,sp.csr_matrix(np.ones((1,n)))])
 b=np.zeros(eq.shape[0]);b[-1]=1
 return opt.linprog(-c,A_eq=eq,b_eq=b,A_ub=None if U is None else -U,b_ub=None if U is None else np.zeros(U.shape[0]),method='highs-ipm',options={'presolve':True,'disp':verbose,'time_limit':time_limit})
if __name__=='__main__':
 n=int(sys.argv[1]);X,A,R,M=getbase(n);stamp(n,A.shape,A.nnz)
 for i in [0,7,6,1,2,3]:
  res=solve(M[i].astype(float),A,verbose=False);stamp('opt',i,res.message,res.fun)
  if res.x is not None:
   stamp('support',(res.x>1e-9).sum(),'triangles',(M@res.x/comb(n,3)).round(6))
   np.save('sol'+str(n)+'_'+str(i),res.x)
  if '--one' in sys.argv:break
