import networkx as nx,numpy as np
rng=np.random.default_rng(308)
def mult(Z,x,y,c=1):
 m=len(Z);W=Z.copy()*c
 W[1:,:]+=x*Z[:-1,:]; W[:,1:]+=y*Z[:,:-1];return W
def check(g,x,n):
 m=len(g);u=np.r_[x[:n],np.zeros(m-n)];v=x-u;K=nx.to_numpy_array(g)+np.eye(m)
 L=2*m+2
 Z=np.zeros((L,L))
 for c in [[]]+list(nx.enumerate_all_cliques(nx.complement(g))):
  i=sum(k<n for k in c);Z[i,len(c)-i]+=x[c].prod()
 i,j=np.indices(Z.shape);M=(i+j)*Z;upper=M.copy()
 for a,b,r,s in zip(K@u,K@v,u,v):
  M=mult(M,a,b)-mult(Z,r,s,0);upper=mult(upper,a,b)+mult(Z,r,s,0)
  Z=mult(Z,a,b)
 rat=M/np.maximum(upper,1e-100)
 if rat.min()<-1e-8:
  idx=np.unravel_index(rat.argmin(),rat.shape)
  print('witness',list(g.edges())[:22],x,n,tuple(map(int,idx)),M[idx],upper[idx],rat.min(),flush=True);return 1
for j in range(1050):
 m=int(rng.integers(2,8));n=int(rng.integers(2,8))
 g=nx.bipartite.random_graph(n,m,rng.uniform(.32,.99),seed=int(rng.integers(1,10**8)))
 if not nx.is_connected(g):continue
 if check(g,np.exp(rng.uniform(-3,3,n+m)),n):break
else:print('none',flush=True)
