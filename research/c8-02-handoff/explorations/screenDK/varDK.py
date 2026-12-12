import numpy as np, networkx as nx
rng=np.random.default_rng(25096)
def evaluate(g,x):
 n=len(g);K=nx.to_numpy_array(g)+np.eye(n)
 q=1/(1+K@x)
 B=q-K@(x*q*q)
 adj=[sum(1<<int(j) for j in np.flatnonzero(K[i])) for i in range(n)]
 cache={0:1}
 def Z(m):
  if m not in cache:
   i=m.bit_length()-1
   cache[m]=Z(m^(1<<i))+x[i]*Z(m&~adj[i])
  return cache[m]
 u=(1<<n)-1
 a=np.array([Z(u-b) for b in adj])/Z(u)
 z=[]
 from itertools import chain
 zc={0:0}
 def F(m):
  if m not in zc:
   i=m.bit_length()-1
   zc[m]=F(m^(1<<i))+x[i]*(Z(m&~adj[i])+F(m&~adj[i]))
  return zc[m]
 z=F(u)/Z(u)
 var=x@a+sum(x[i]*F(u-adj[i]) for i in range(n))/Z(u)-z*z
 t=np.array([[Z(u-(adj[i]|adj[j]))/Z(u) for j in range(n)] for i in range(n)])
 E=((np.outer(x,x)*K*t)*(q[:,None]-q)**2).sum()/2
 s=1-a-(K*t)@x
 return var-x@(q*q), x@(a*a-q*q), 2*x@(q*(a-q))+E+x@(s*q*q), x@(a-q),x@(q*(a-q))
mins=[0]*5; rec=[None]*5
for j in range(8000):
 n=rng.integers(4,17)
 g=nx.gnp_random_graph(n,rng.uniform(.14,.95),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 x=np.exp(rng.uniform(-8,8,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-4,7)))
 r=evaluate(g,x)
 for i,v in enumerate(r):
  if v<mins[i]:
   mins[i]=v;rec[i]=(list(g.edges()),x,r)
print(mins)
print(rec[0] or rec[2] or rec[1])
