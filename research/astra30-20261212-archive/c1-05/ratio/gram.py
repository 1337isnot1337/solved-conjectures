import sys, itertools, math
import numpy as np, scipy.optimize as so,networkx as nx
from math import comb,sqrt
q=int(sys.argv[1]); dmax=int(sys.argv[2]) if len(sys.argv)>2 else q
rels=[(a,b,d) for a in range(1,q+1) for b in range(a,q+1) for d in range(max(1,a+b-q),min(a,dmax)+1) if not a==b==d]
fam=[]
def coef(m,i,j,k):
 if 0<=k<=i and 0<=j-k<=m-i: return comb(i,k)*comb(m-i,j-k)/comb(m,j)
 return 0
for m in range(1,1+q//2):
 n=q-m
 types=[(i,j) for i in range(m+1) for j in range(n+1) if 2*i>m or 2*j>n]
 g=nx.Graph();g.add_nodes_from(types)
 g.add_edges_from((u,v) for u,v in itertools.combinations(types,2) if u[0]+v[0]>m or u[1]+v[1]>n)
 for C in nx.find_cliques(g):
  C.sort(key=lambda x:(sum(x),x[0])); r=len(C)
  t=np.zeros((q+len(rels),r,r))
  for h,(i,j) in enumerate(C):
   a=i+j
   t[a-1,h,h]=1
   for z,(i1,j1) in enumerate(C):
    b=i1+j1
    if a>b: continue
    for d in range(max(1,a+b-q),min(a,dmax)+1):
     if a==b==d:continue
     y=rels.index((a,b,d))
     ck=sum(coef(m,i,i1,k)*coef(n,j,j1,d-k) for k in range(0,d+1))
     p=ck/coef(q,a,b,d)*sqrt(comb(m,i)*comb(n,j)*comb(m,i1)*comb(n,j1)/comb(q,a)/comb(q,b))
     t[q+y,h,z]+=p/2;t[q+y,z,h]+=p/2
  fam.append((m,C,t))
print('q',q,'rels',len(rels),'families',len(fam),flush=True)
cols=[];desc=[]
def add(i,v):
 t=fam[i][2]
 cols.append(np.einsum('kij,i,j->k',t,v,v));desc.append((i,v))
for i,(_,c,_) in enumerate(fam): add(i,np.ones(len(c)))
for round in range(501):
 mat=np.stack(cols)
 ret=so.linprog(np.r_[np.ones(q),np.zeros(len(rels))],A_ub=mat*np.r_[-np.ones(q),np.ones(len(rels))],b_ub=np.zeros(len(cols)),A_eq=np.array([[0]*q+[1]*len(rels)]),b_eq=[1],method='highs',options={'threads':1,'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 h=ret.x; new=0; up=0
 for i,(_,c,t) in enumerate(fam):
  a=np.einsum('i,ijk->jk',h*np.r_[-np.ones(q),np.ones(len(rels))],t)
  val,vec=np.linalg.eigh(a)
  if val[-1]>1e-8:
   add(i,abs(vec[:,-1]));new+=1
  up=max(up,val[-1])
 if round%25==0:print(round,ret.fun,up,len(cols),flush=True)
 if not new or up<1.e-7 or ret.fun>.38 and q>=7:break
print('bounds',ret.fun,ret.fun+q*up)
print('dual',[(a,round1) for a,b in zip(range(1,q+1),h) if (round1:=float('%.4f'%b))])
print('support',[(r,float('%.4f'%v)) for r,v in zip(rels,h[q:]) if v>1e-4])
y=-ret.ineqlin.marginals
print('costs',np.round(mat.T[:q]@y,5))
import pickle
pickle.dump((fam,rels,desc,y),open('g%d.%d'%(q,dmax),'wb'))
