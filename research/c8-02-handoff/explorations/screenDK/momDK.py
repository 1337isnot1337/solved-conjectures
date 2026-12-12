import networkx as nx,numpy as np
from scipy.optimize import linprog
rng=np.random.default_rng(982)
def check(g,x,mode):
 n=len(g);K=nx.to_numpy_array(g)+np.eye(n)
 c=[[]]+list(nx.enumerate_all_cliques(nx.complement(g)))
 U=np.zeros((len(c),n))
 for i,v in enumerate(c):U[i,v]=1
 H=(U@K==0).astype(float)
 q=1/(1+K@x)
 L=1+((1-K)*(1/(1+K@((1-K)*x).T)).T)@x-q@x
 A=np.column_stack((U-x*H,np.ones(len(H))))
 # directional detailed balance: P(i in I,Y_j=1)/x_i = P(j in I,Y_i=1)/x_j
 if mode==2:
  W=[U[:,i]*(U@K[:,j]==1)/x[i]-U[:,j]*(U@K[:,i]==1)/x[j] for i,j in g.edges()]
  A=np.column_stack((A,np.array(W).T))
  last=n
 else:last=n
 costs=U@L-x@(q*q) if mode==1 else U.sum(1)-x@q
 res=linprog(costs,A_eq=A.T,b_eq=np.eye(A.shape[1])[last],options={'threads':1})
 if res.success and res.fun<-1e-8:
  print(mode,list(g.edges()),x,res.fun,[(c[i],round(r,4)) for i,r in enumerate(res.x) if r>1e-7],flush=True);return 1
for mode in [0,1,2]:
 for j in range(800):
  n=int(rng.integers(5,12))
  g=nx.gnp_random_graph(n,rng.uniform(.15,.85),seed=int(rng.integers(1,10**8)))
  if nx.is_connected(g) and check(g,np.exp(rng.uniform(-4,5,n)),mode):break
 else:print('no negative',mode,flush=True)
