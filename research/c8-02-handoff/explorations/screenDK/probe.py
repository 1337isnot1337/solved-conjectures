import networkx as nx
from collections import Counter
import itertools
def compute(g,B=0):
 n=len(g);adj=[{v}|set(g[v]) for v in range(n)]
 d=Counter()
 for mon in itertools.product(*(x | ({n} if B else set()) for x in adj)):
  fixed={i for i,j in enumerate(mon) if i==j}
  m=[0]*(n+1)
  for j in mon:m[j]+=1
  for c in nx.enumerate_all_cliques(nx.complement(g)):
   if len(c)<=2:continue
   q=len(c)-len(fixed&set().union(*(adj[i] for i in c))) -sum(mon[i]==n for i in c)
   for j in c:m[j]+=1
   d[len(c),tuple(m)]+=q
   for j in c:m[j]-=1
 if d and min(d.values())<0:
  print('BAD',list(g.edges()),d.most_common()[-3:])
  return True
for n in range(3,8):
 for g in nx.graph_atlas_g():
  if len(g)==n and nx.is_connected(g):
   if compute(g):quit()
 print(n,'ok')
