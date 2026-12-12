import numpy as np, scipy.optimize as so, scipy.sparse as sp
import networkx as nx,sys,itertools,warnings,math
warnings.filterwarnings('ignore','Unrecognized options passed')
rng=np.random.default_rng(1990)
def cliques(r,L):
 if r==0: yield []
 else:
  for i in range(L+1):
   for p in cliques(r-1,L-i):yield p+[i]
def data(r,L):
 levels=np.array([u for u in cliques(r,L) if np.count_nonzero(u)>1],float)
 i,j=np.triu_indices(r);d=i==j
 A=levels[:,i]*levels[:,j];A[:,d]=(A[:,d]-levels)*.5
 c=np.ones(len(levels))
 return i,j,d,sp.csc_matrix(A),c
def test(prog,H,x,c=2**.5-1):
 i,j,d,A,b=prog
 a=x[i]*x[j]; a[d]*=.5
 h=H[i,j]
 v=a*(1+2*c*h)
 res=so.linprog(-v,A_ub=A,b_ub=b,bounds=[(-100,0 if u else 1) for u in d],method='highs',options={'threads':1,'parallel':False})
 mat=np.zeros_like(H,dtype=float);mat[i,j]=mat[j,i]=res.x
 return -res.fun-c*(a@h),mat
def check(prog,G,n=7):
 H=nx.to_numpy_array(G)
 r=len(G)
 cand=[np.ones(r)/r]+[rng.dirichlet(np.ones(r)*2) for _ in range(n-1)]
 best=-10
 for x in cand:
  v,M=test(prog,H,x)
  if v>best:best=v;bg=(x,M)
 return best,bg
for n,L in ((2,8),(3,9),(4,8),(5,7),(6,5)):
 print('start',n,L,flush=True);prob=data(n,L);best=-10
 for g in nx.graph_atlas_g():
  if len(g)!=n or not g.number_of_edges() or max(nx.triangles(g).values())>0: continue
  v,(x,M)=check(prob,g,10)
  if v>best:best=v
  if v>1e-7:
   print('possible',n,v,g.edges(),np.round(x,4),np.round(M,4),flush=True)
   if v>.001:break
 print('end',best,flush=True)
