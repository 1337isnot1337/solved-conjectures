from examples import *
import networkx as nx
for G in [W(),G12]:
 for C in list(combinations(colors,1))+list(combinations(colors,2))+list(combinations(colors,3)):
  R=nx.Graph([(i,j)for i,j in product(range(len(G)),repeat=2) if G[i][j] in C])
  if not nx.is_connected(R) or nx.is_bipartite(R):print(len(G),*C, 'bip' if nx.is_bipartite(R) else '',sorted(map(len,nx.connected_components(R))))
