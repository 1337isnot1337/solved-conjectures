import networkx as nx
from pathlib import Path
from collections import Counter
L=Path("census.sample").read_bytes().splitlines()
R=[list(map(int,z.split())) for z in open("anti.fsample")]
rows=[]
for i,m,D,d,t in R:
 if t:continue
 g=nx.from_graph6_bytes(L[i-1]); sets=list(nx.find_cliques(nx.complement(g)))
 a=sum(len(s)>=5 for s in sets)
 rows.append((a,i,m,D,d,max(map(len,sets))))
print(len(rows),sorted(rows)[:10],sorted(rows)[-1])
for d in range(1,7):
 print(d, len([x for x in rows if x[4]==d]), sorted([x for x in rows if x[4]==d])[:3])
