from flint import fmpz_mat as M
import networkx as nx
from itertools import product
from collections import Counter
from math import prod

C=Counter()
for g in nx.graph_atlas_g():
 n=len(g)
 if not n:continue
 A=M([[int(g.has_edge(i,j)) for j in range(n)] for i in range(n)])
 I=M([[int(i==j) for j in range(n)] for i in range(n)])
 F=A.charpoly().factor()[1]
 ranks=[];supports=[];patterns=[]
 for f,m in F:
  h=M(n,n)
  for c in f.coeffs()[::-1]:h=h*A+I*c
  V,k=h.nullspace()
  assert k==f.degree()*m
  ranks.append(k)
  supports.append(sum(any(V[i,j] for j in range(k)) for i in range(n)))
  patterns.append([tuple(int(V[i,j]) for i in range(n)) for j in range(k)])
 masks=set()
 for z in product((1,-1),repeat=n-1):
  x=z+(1,)
  masks.add(sum((1<<i) for i,b in enumerate(patterns) if any(sum(a*t for a,t in zip(x,v)) for v in b)))
 d=len(F)
 sums=1<<d
 good=[False]*sums
 for h in masks:good[h]=True
 for h in range(sums-1,-1,-1):
  if good[h]:
   for i in range(d):good[h&~(1<<i)]=True
 for h in range(1,sums):
  C['families']+=1
  S=[i for i in range(d) if h&(1<<i)]
  s=sum(ranks[i]==1 for i in S)
  for i in S:
   if ranks[i]>s or supports[i]>2*len(S)-2:
    assert good[h]==good[h^(1<<i)], (g,h,i)
    C['deletions']+=1
   if good[h^(1<<i)] and not good[h]:
    C['essential']+=1
    assert any(i in T and sum(ranks[j] for j in T)<2*len(T)-1 for u in range(1,sums) if (u&h)==u and (T:=[j for j in S if u&(1<<j)]))
 simple=sum((1<<i) for i,r in enumerate(ranks) if r==1)
 assert any(x|simple==sums-1 and d-x.bit_count()<=simple.bit_count()//2 for x in masks)
 C['graphs']+=1
 if nx.is_connected(g) and not good[-1]:
  C['connected exceptions']+=1;print('exception',g.name,n,g.number_of_edges())
print(C)
