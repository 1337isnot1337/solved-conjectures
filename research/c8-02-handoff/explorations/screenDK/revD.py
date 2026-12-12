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
 W=x*q**3
 A=((K@W)[:,None]+(K@W)[None,:]-2*(K*W)@K)
 D=(a[:,None]-a)*(B[:,None]-B)
 tri=K==1
 np.fill_diagonal(tri,False)
 return ((D*tri).sum(),((D+A)*tri).sum(),(D[tri]<0).mean(),(D[tri]+A[tri]<0).mean(),a,B,q)
best=0; cnt=[0,0];big=0
for j in range(26000):
 n=rng.integers(4,19)
 g=nx.gnp_random_graph(n,rng.uniform(.2,.89),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 if any(set(g[v])-{w}<=set(g[w]) for v in g for w in g[v]):continue
 big+=1
 x=np.exp(rng.uniform(-4,5,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-3,5)))
 d,e,f,h,*a=evaluate(g,x)
 cnt[0]+=d<-1e-12;cnt[1]+=e<-1e-12
 if h>best:
  best=h; gg=g;xx=x
 if h>=1:break
print(big,cnt,best)
if best:print(list(gg.edges())[:44]);print(xx,evaluate(gg,xx))
