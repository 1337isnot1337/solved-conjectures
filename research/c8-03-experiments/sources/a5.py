import networkx as nx,collections
graphs=[nx.from_graph6_bytes(x) for x in open('census5.g6','rb').read().splitlines()]
def info(g):
 m=g.number_of_edges()
 sets=list(nx.find_cliques(nx.complement(g)))
 deg=sorted(dict(g.degree()).values())
 w=sum(1 for v in g if len(set(g[v]))==max(len(i) for i in sets if set(g[v]).issubset(i)))
 return m, len(sets), w, max(map(len,sets)), ''.join(str(d) for d in deg)
if __name__=='__main__':
 rows=[(info(g),i+1) for i,g in enumerate(graphs)]
 print(collections.Counter(a[0] for a,i in rows))
 for a,i in sorted(rows,reverse=True)[:16]:print(i,*a)
 print("maximal",sum(a[2]==22 for a,i in rows))
