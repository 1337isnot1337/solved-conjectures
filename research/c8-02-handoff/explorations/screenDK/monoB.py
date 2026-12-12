import networkx as nx,itertools,sys
from collections import Counter
def compute(g):
 n=len(g);b=n*2+3
 powers=[b**i for i in range(n)];z={sum(powers[i] for i in c):len(c) for c in [[]]+list(nx.enumerate_all_cliques(nx.complement(g)))}
 Z=Counter({v:1 for v in z});M=Counter(z)
 for i in range(n):
  ww=Z.copy();mm=M.copy()
  for j in [i,*g[i]]:
   p=powers[j]
   for k in Z:
    ww[k+p]+=Z[k];mm[k+p]+=M[k]-((i==j)*Z[k])
  Z=ww;M=mm
 if min(M.values())<0:
  bad=min(M,key=M.get)
  print('bad',n,list(g.edges()),[(bad//t)%b for t in powers],M[bad],flush=True);return True
import random
rng=random.Random(4032)
for j in range(110):
 n=rng.randrange(6,9)
 if j%3==0:g=nx.gnp_random_graph(n,rng.uniform(.1,.45),seed=rng)
 elif j%3==1:
  g=nx.random_labeled_tree(n,seed=rng)
 else:
  m=rng.randint(2,n-2);g=nx.bipartite.random_graph(m,n-m,rng.uniform(.43,.99),seed=rng)
 if nx.is_connected(g) and len(g.edges())<13 and compute(g):break
else:print('none',flush=True)
