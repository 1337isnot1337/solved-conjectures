import numpy as np, scipy.sparse as sp, itertools,math,networkx as nx
import clarabel as cl
from itertools import combinations
P=[1,2,4,8];D=[3,5,6,9,10,12];Q=[7,11,13,14];U=15
E=[(i,j) for i,j in combinations(range(1,16),2) if i&j]
X=[(i,15) for i in P]
B=[(i,j) for i,j in E if i in D and j in D]
C=[sorted(s) for s in nx.find_cliques(nx.Graph(E))]
K=[(i,c) for c,S in enumerate(C) for i in S]
K2=[(i,j,c) for i,j in E for c,S in enumerate(C) if i in S and j in S]
n=len(K)+len(K2)+1
def lp():
 rows=[];cols=[];vals=[];b=[];cones=[cl.NonnegativeConeT(15+len(E))]
 def add(rhs,*args):
  for j,x in args:
   rows.append(len(b));cols.append(j);vals.append(x)
  b.append(rhs)
 for i in range(1,16):add(1,*[(u,1) for u,(j,c) in enumerate(K) if i==j])
 for i,j in E:add(0,(n-1,1),*[(u+len(K),-1) for u,(i1,j1,c) in enumerate(K2) if (i1,j1)==(i,j)])
 for u,(i,j,c) in enumerate(K2):
  i1=K.index((i,c));j1=K.index((j,c))
  add(0,(i1,-1),(j1,-1));add(0,(i1,-1),(j1,1));add(0,(len(K)+u,-2));cones.append(cl.SecondOrderConeT(3))
 A=sp.csc_matrix((vals,(rows,cols)),shape=(len(b),n),dtype=float)
 settings=cl.DefaultSettings();settings.verbose=False;settings.max_threads=1
 return cl.DefaultSolver(sp.csc_matrix((n,n)),np.r_[np.zeros(n-1),-1],A,np.array(b,dtype=float),cones,settings),np.array(b,dtype=float)
solver,b=lp()
def go(req,detail=0):
 z=b.copy()
 z[15:15+len(E)]=[-req.get(ij,0.) for ij in E]
 solver.update(b=z);res=solver.solve()
 if detail:
  print('status',res.status,'margin',round(res.x[-1],7),'dual',[(ij,round(y,3)) for ij,y in zip(E,res.z[15:]) if y>1e-4])
 return res
maxg=1-2/7/(2-2**.5);ming=3/7
def maximal(k22=False):
 tri=[set(combinations(T,2)) for T in combinations(D,3) if all((i,j) in B for i,j in combinations(T,2))]
 if not k22:
  tri+=[set((min(i,j),max(i,j)) for i in [a,15-a] for j in [b,15-b]) for a,b in combinations([3,5,6],2)]
 def ok(M):return not any(T<=M for T in tri)
 def perm(i,s):return sum(b for a,b in zip(P,s) if a&i)
 seen=set()
 for k in range(12,0,-1):
  for x in combinations(B,k):
   M=set(x)
   if x in seen or not ok(M) or any(ok(M|{e}) for e in set(B)-M):continue
   for L in itertools.permutations(P):
    seen.add(tuple(sorted(tuple(sorted((perm(i,L),perm(j,L)))) for i,j in M)))
   yield x
def initial(x0,b0,rest=True):
 return {ij:maxg if ij in x0 or ij in b0 or rest and ij not in X+B else ming for ij in E}
if __name__=='__main__':
 print(len(C),len(E),len(B),len(K2),maxg)
 for H in maximal():
  ans=[]
  for x in [[],X[:3],X]:
   ans.append(tuple(round(go(initial(x,H,r)).x[-1],6) for r in [True,False]))
  print(H,ans,flush=True)
 go(initial(X[:3],next(maximal())),1)
