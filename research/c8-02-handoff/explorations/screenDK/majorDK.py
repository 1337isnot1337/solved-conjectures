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
 return min(x@((a-v).clip(0)-(q-v).clip(0)) for v in a),x@(a*a-q*q),a,q
for j in range(40000):
 n=rng.integers(4,18)
 g=nx.gnp_random_graph(n,rng.uniform(.05,.98),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 x=np.exp(rng.uniform(-8,8,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-4,7)))
 r=evaluate(g,x)
 if r[0]<-1e-8:
  print(list(g.edges()),x,r);break
else: print('none')
