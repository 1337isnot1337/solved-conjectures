import numpy as np, scipy.sparse as sp, itertools,math,networkx as nx
import clarabel as cl
from itertools import combinations
P=[1,2,4,8,16]; U=31;V=list(range(1,32))
def typ(i):return i.bit_count()
def typ2(ij):return tuple(sorted(map(typ,ij)))
def typ3(ij):return (*typ2(ij),typ(ij[0]&ij[1]))
G=[[],*[[i for i in V if typ(i)==k] for k in range(1,6)]]
E=[(i,j) for i,j in combinations(V,2) if i&j]
X=[(i,31) for i in P]
B=[(i,j) for i,j in E if typ(i&j)==1 and typ(i)+typ(j)>=4]
B0=[(i,j) for i,j in B if typ(i)<=3 and typ(j)<=3]
C0=[sorted(s) for s in nx.find_cliques(nx.Graph(E))]
C=[s for s in C0 if any(i in P for i in s) or not any(i in G[2] for i in s) or any(all(j&t and typ(j&t)==2 for j in s if j in G[2]) and sum(1 for j in s if j in G[2])==3 for t in G[3])]
import sys
if 'all' in sys.argv: C=C0
if 'd' in sys.argv:E=[ij for ij in E if typ(ij[0]&ij[1])==1]
K=[(i,c) for c,S in enumerate(C) for i in S];idx={k:u for u,k in enumerate(K)}
K2=[(i,j,c) for i,j in E for c,S in enumerate(C) if i in S and j in S]
n=len(K)+len(K2)+1
def lp():
 rows=[];cols=[];vals=[];b=[];cones=[cl.NonnegativeConeT(31+len(E)+len(K))]
 def add(rhs,*args):
  for j,x in args:
   rows.append(len(b));cols.append(j);vals.append(x)
  b.append(rhs)
 for i in V:add(1,*[(u,1) for u,(j,c) in enumerate(K) if i==j])
 inc={e:[] for e in E}
 for u,(i,j,c) in enumerate(K2):inc[i,j].append((len(K)+u,-1))
 for ij in E:add(0,(n-1,1),*inc[ij])
 for u in range(len(K)):add(0,(u,-1))
 for u,(i,j,c) in enumerate(K2):
  i1=idx[i,c];j1=idx[j,c]
  add(0,(i1,-1),(j1,-1));add(0,(i1,-1),(j1,1));add(0,(len(K)+u,-2));cones.append(cl.SecondOrderConeT(3))
 A=sp.csc_matrix((vals,(rows,cols)),shape=(len(b),n),dtype=float)
 settings=cl.DefaultSettings();settings.verbose=False;settings.max_threads=1
 settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-6
 return cl.DefaultSolver(sp.csc_matrix((n,n)),np.r_[np.zeros(n-1),-1],A,np.array(b,dtype=float),cones,settings),np.array(b,dtype=float)
solver,b=lp()
def go(req,detail=0):
 z=b.copy()
 z[31:31+len(E)]=[-req.get(ij,0.) for ij in E]
 solver.update(b=z);res=solver.solve()
 if detail:
  import collections
  w=[(ij,round(y,4)) for ij,y in zip(E,res.z[31:]) if y>1e-4]; c=collections.Counter()
  for ij,y in w:c[typ3(ij)]+=y
  print('margin',round(res.x[-1],6),'dual',[(r,round(y,3)) for r,y in sorted(c.items())],'time',round(res.solve_time,2),'n',len(w),flush=True)
  if detail==2:print(w)
 return res
maxg=(1-5/14)/2**.5;ming=2/7
def req(he,mid=ming,oth=maxg,zero=True):
 G=nx.Graph(list(he));G.add_nodes_from(V)
 return {ij:maxg if ij in he else 0. if zero and set(G[ij[0]])&set(G[ij[1]]) else mid if ij in B else oth for ij in E}
if __name__=='__main__':
 print(len(C),len(E),len(B),len(K2),maxg,flush=True)
 for a in [E,[e for e in E if e!=X[4]],[e for e in B if typ2(e)==(2,3)],[e for e in B if not typ2(e)==(2,3)],[(i,j) for i,j in B if typ(i)%2!=typ(j)%2],[e for e in B if typ2(e)==(2,2)]]:
  print('edges',len(a),flush=True); go(req(a),1)
 if 'rnd' in sys.argv:
  rng=np.random.default_rng(23)
  for k in range(30):
   ind=rng.integers(0,2,32); he=[(i,j) for i,j in B if ind[i]!=ind[j]]
   if set(X)<=set(he):he.remove(X[4])
   go(req(he),1)
