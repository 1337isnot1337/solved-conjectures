import networkx as nx
from itertools import product
from functools import cache
def check(k):
 adj=[[] for i in range(6)]
 for i,j in [(0,1),(1,2),(1,3),(1,5),(2,3),(2,5),(3,4),(3,5)]:adj[i].append(j);adj[j].append(i)
 L=[{3},{0,1},{0,2},{1,2},{1,2},{3}]
 if k==5:
  for s in L:s.add(4)
 @cache
 def win(p):
  if -1 not in p:return True
  a=p.count(-1)%2==1
  moves=[]
  for i,c in enumerate(p):
   if c!=-1:continue
   opts=L[i].difference(p[j] for j in adj[i])
   if not opts:return False
   moves.extend((i,c) for c in opts)
  return (any if a else all)(win(p[:i]+(c,)+p[i+1:]) for i,c in moves)
 p=(-1,)*6
 assert win(p)==(k==4)
 if k==5:assert not win(p[:5]+(4,))
 print(k,win(p),win.cache_info())
for k in [4,5]:check(k)
def build(n,h):
 g=nx.Graph()
 Z=[('Z',j)for j in range(h+h%2)]
 for i in range(2*n+1):
  X=[(i,'x',j)for j in range(h+(1-h%2))]
  Y=[[(i,j,a)for a in range(h+h%2)]for j in range(3)]
  g.add_edges_from(product(X,Z+[(i,'s'),(i,'h')]+sum(Y,[])))
  for j in range(3):g.add_edges_from(product([(i,'t',j)],Y[j]))
 assert len(g)%2==0 and nx.is_bipartite(g) and nx.node_connectivity(g)>=h
 print(n,h,len(g),len(g.edges),nx.node_connectivity(g))
for n,h in [(1,3),(2,4),(2,5)]:build(n,h)
