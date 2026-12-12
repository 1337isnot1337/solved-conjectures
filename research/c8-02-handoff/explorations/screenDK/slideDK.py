import networkx as nx,numpy as np

rng=np.random.default_rng(982)
def check(g,x,mode):
 n=len(g);K=nx.to_numpy_array(g)+np.eye(n)
 c=[[]]+list(nx.enumerate_all_cliques(nx.complement(g)))
 U=np.zeros((len(c),n))
 for i,v in enumerate(c):U[i,v]=1
 H=(U@K==0).astype(float)
 q=1/(1+K@x)
 L=1+((1-K)*(1/(1+K@((1-K)*x).T)).T)@x-q@x
 S=U@K
 charge=np.sum(np.where(S>=2,(U*q)@K-q,0)*x,axis=1)
 assert abs(charge[0])<1e-9
 neg=np.flatnonzero(charge<-1e-8)
 if not len(neg):return
 d={frozenset(v):i for i,v in enumerate(c)}
 done=set()
 for z in neg:
  if z in done:continue
  st=[z];done.add(z);reach=[]
  while st:
   i=st.pop();reach.append(i);s=frozenset(c[i])
   for v in np.flatnonzero((S[i]==1)&(U[i]==0)):
    a,=(set(g[v])&s)
    j=d[(s-{a})|{int(v)}]
    if j not in done:done.add(j);st.append(j)
  w=np.exp(U[reach]@np.log(x))
  avg=w@charge[reach]/w.sum()
  if avg<-1e-8:
   print('negative',list(g.edges())[:30],x,avg,[c[i] for i in reach[:14]],flush=True);return 1
for j in range(4500):
 n=int(rng.integers(4,14))
 g=nx.gnp_random_graph(n,rng.uniform(.1,.78),seed=int(rng.integers(1,10**8)))
 if nx.is_connected(g) and check(g,np.exp(rng.uniform(-6,7,n)),2):break
else:print('no negative',flush=True)
