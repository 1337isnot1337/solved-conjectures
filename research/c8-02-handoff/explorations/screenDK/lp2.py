import numpy as np, networkx as nx
from scipy.optimize import linprog
rng=np.random.default_rng(891)
def testD(g,x,kind=0,display=False):
 n=len(x)
 K=nx.to_numpy_array(g)+np.eye(n)
 q=1/(1+K@x)
 r=K@(x*q)
 B=q-K@(x*q**2)
 T=q*q-K@(x*q**3)
 updated=1/(1+K@((1-K)*x).T)
 L=1+((1-K)*updated.T)@x-q@x
 mat=list(-np.eye(n)-K*x)
 rhs=[-1]*n
 cls=([1]*n)
 for i in range(n):
  y=np.eye(n)[i]
  mat.extend([L[i]*y,B[i]*y*kind])
  rhs.extend([B[i],T[i]*kind]);cls.extend([1,0])
 mat.extend([x,-x]);rhs.extend([x@q,-x@q]);cls.extend([0,0])
 for i in range(n):
  for j in np.flatnonzero(K[i]):
   U=(K[j]*(1-K[i]))
   w=np.eye(n)[i]-np.eye(n)[j]
   mat.append(w-x*U/(1+x[i]))
   rhs.append(0);cls.append(0)
   mat.append(np.eye(n)[i]/np.prod(1+x*U)-np.eye(n)[j])
   rhs.append(0);cls.append(0)
   mat.append(np.eye(n)[i]*(1-U@(x/(1+x)))-np.eye(n)[j])
   rhs.append(0);cls.append(0)
 if kind>0:
  for i,j in g.edges():
   w=np.eye(n)[i]-np.eye(n)[j]
   mat.append(w*(B[i]-B[j]))
   rhs.append(-((K[i]-K[j])**2)@(x*q**3));cls.append(0)
 # a=maximal supports for vertices
 res=linprog([0]*n+[-1],A_ub=np.column_stack((mat,cls)),b_ub=rhs,bounds=[(0,1/(1+y)) for y in x]+[(None,None)],options={'threads':1})
 if res.success and res.x[-1]>1e-7:
  if display:
   print('witness',n,x, list(g.edges()),res.fun)
   print('x,q,B,T,L,a')
   print(np.array([x,q,B,T,L,res.x[:-1]]).T)
  return True
 return False
if __name__=='__main__':
 for k in [0,1]:
  for g in [nx.star_graph(8),nx.complete_bipartite_graph(2,8),nx.complete_multipartite_graph(10,2,1),nx.complete_bipartite_graph(6,30)]:
   for t in (1.,8.,20.,.3):
    if testD(g,np.ones(len(g))*t,k,True):break
  for j in range(6000):
   n=int(rng.integers(3,15))
   g=nx.gnp_random_graph(n,rng.uniform(.1,.91),seed=int(rng.integers(1,10**8)))
   if not nx.is_connected(g):continue
   x=np.exp(rng.uniform(-3,4,n))
   if testD(g,x,k,True):break
  else:print('random excludes',k)
