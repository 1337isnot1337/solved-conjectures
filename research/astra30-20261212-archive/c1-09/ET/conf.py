from orbit import *
from pairs import comp,key
import networkx as nx
def conflict(G):
 r=rows(G)
 A=nx.Graph()
 A.add_nodes_from(r)
 A.add_edges_from((u,v)for u,v in combinations(r,2) if not comp(u,v))
 return A
if __name__=='__main__':
 for w in orbits(3):
  G=graph(3,w);A=conflict(G);D=Counter(d for v,d in A.degree)
  print(key(w),len(A),A.size(),D,sorted((len(z)for z in nx.connected_components(A) if len(z)>1),reverse=True),flush=True)
  a=1
  for z in nx.connected_components(A):
   if len(z)<=1:continue
   if len(z)>57: a=0;break
   a*=sum(1 for p in nx.find_cliques(nx.complement(A.subgraph(z))))
  print(' MIS',a,flush=True)
