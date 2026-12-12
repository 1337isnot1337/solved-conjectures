import numpy as np, networkx as nx
rng=np.random.default_rng(91495)
def test(g,x,show=False):
 K=nx.to_numpy_array(g)+np.eye(len(g))
 q=1/(1+K@x)
 r=K@(x*q)
 B=q-K@(x*q**2)
 L=1+((1-K)*(1/(1+K@((1-K)*x).T)).T)@x-q@x
 fail=L<-1e-7
 ub=1/(1+np.einsum('ij,ij->i',K*x,np.exp(-((1-K)*x)@K)))
 rat=np.where(fail,ub*L/np.minimum(B,-1e-9),0)
 if show:
  print(np.c_[x,q,r,B,L,ub,rat])
 return rat[fail] if (B*L>0).all() else []
best=0; nb=0
for j in range(45000):
 n=rng.integers(4,25)
 g=nx.gnp_random_graph(n,rng.uniform(.1,.98),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 x=np.exp(rng.uniform(-4,5,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-5,5)))
 rat=test(g,x)
 if len(rat):
  nb+=1
  if rat.min()>best:
   best=rat.min(); gg=g;xx=x
  if best>1.000001:break
print('best',best,'of',nb)
print(list(gg.edges())[:35]);test(gg,xx,True)
