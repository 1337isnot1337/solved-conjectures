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
 r=K@(x*q)
 b=1-r
 L=1+((1-K)*(1/(1+K@((1-K)*x).T)).T)@x-q@x
 L=b+((1-K)*((K*x)@K))@(x*q*q)
 R=q-K@(x*q*q)
 return x@(a*b-q*q),x@(a*L-q*q),np.max(a*b-R),np.max(a*L-R),a,q,b,L
cnt=np.zeros(4)
best=[0]*4
for j in range(7200):
 n=rng.integers(4,18)
 g=nx.gnp_random_graph(n,rng.uniform(.05,.98),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 x=np.exp(rng.uniform(-5,5,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-4,7)))
 r=evaluate(g,x)
 for i in (1,3):
  if r[i]<-1e-9:
   cnt[i]+=1
   if cnt[i]==1:print(i,list(g.edges())[:24],x,r,flush=True)
print(cnt)
