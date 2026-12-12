from itertools import combinations,product
from collections import Counter
import json,networkx as nx
def classify(G):
 n=len(G); V=range(n)
 T=Counter(''.join(map(str,sorted((G[i][j],G[i][k],G[j][k])))) for i,j,k in combinations(V,3) if len({G[i][j],G[i][k],G[j][k]})==3)
 print('T',len(T),dict(T))
 print('loops',Counter(G[i][i] for i in V))
 for h in [1,2,3]:
  for R in combinations(range(6),h):
   A=nx.Graph((i,j)for i in V for j in V if G[i][j] in R)
   if not nx.is_connected(A) or nx.is_bipartite(A):
    print(''.join(map(str,R)),sorted(map(len,nx.connected_components(A))),nx.is_bipartite(A))
if __name__=='__main__':
 for i,G in json.load(open('rich.json')).items():
  print(i);classify(G)
