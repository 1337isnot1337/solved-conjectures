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
for n in range(3,8):
 for g in nx.graph_atlas_g():
  if len(g)==n and nx.is_connected(g) and nx.is_bipartite(g):
   if compute(g):quit()
 print(n,'ok',flush=True)
