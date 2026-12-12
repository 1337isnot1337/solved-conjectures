import numpy as np, networkx as nx
rng=np.random.default_rng(91495)
def test(g,x,show=False):
 K=nx.to_numpy_array(g)+np.eye(len(g))
 q=1/(1+K@x)
 r=K@(x*q)
 B=q-K@(x*q**2)
 L=1+((1-K)*(1/(1+K@((1-K)*x).T)).T)@x-q@x
 bound=B/L
 upper=np.minimum(1/(1+x),np.where(L>0,bound,1e99))
 lower=np.where(L<0,bound,0)
 for i in np.flatnonzero(L<0):
  upper[i]=min(upper[i],1/(1+K[i]@(x*np.exp(-(K@((1-K[i])*x))))))
  if upper[i]<lower[i]:return None
 if (upper<=lower).any(): return None
 target=x@q;var=x@(q*q)
 if x@upper<target or x@lower>target:return None
 u=0;v=1
 for j in range(40):
  m=(u+v)/2
  a=np.minimum(upper,np.maximum(m,lower))
  if x@a>target:v=m
  else:u=m
 rat=(x@(a*a))/var
 if show:
  print(np.c_[x,q,B,L,lower,upper,a])
  print(rat,target,var)
 return rat
def sweep():
 best=1e9; jj=0
 for j in range(10000):
  n=rng.integers(4,24)
  if j%2:
   g=nx.gnp_random_graph(n,rng.uniform(.1,.98),seed=int(rng.integers(1,10**8)))
  else:
   sizes=rng.multinomial(n,np.ones(4)/4)
   g=nx.complete_multipartite_graph(*[int(s) for s in sizes if s>0])
  if not nx.is_connected(g) or nx.density(g)==1:continue
  x=np.exp(rng.uniform(-4,5,n)) if rng.random()<.7 else np.full(n,np.exp(rng.uniform(-5,5)))
  rat=test(g,x)
  if rat is not None:
   jj+=1
   if rat<best:
    best=rat; gg=g; xx=x
   if rat<.999998:break
 print('best',best,'of',jj)
 if jj:print(list(gg.edges())[:22]);test(gg,xx,True)
if __name__=='__main__':sweep()
