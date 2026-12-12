def sample(m,n,edges):
 A=range(m);B=range(n)
 E=[('v','u'),('v','w')]
 for a in A:E += [('u',f'a{a}'),(f'a{a}',f'y{a}')]
 for b in B:E += [('w',f'b{b}'),(f'b{b}',f'z{b}')]
 for a in A:
    for b in B:
        if (a,b) in edges:E.append((f'y{a}',f'z{b}'))
        else:E += [(f'a{a}',f'f{a}_{b}'),(f'b{b}',f'f{a}_{b}')]
 V={v for e in E for v in e}
 N={v:{x for x,y in E if y==v}|{y for x,y in E if x==v} for v in V}
 R=[{v:{v} for v in V}]
 for j in range(5):R.append({v:set().union(*(N[x] for x in R[-1][v])) for v in V})
 assert not any(v in R[5][v] for v in V)
 far=[(e,f) for e in E for f in E if not set(f)&(R[2][e[0]]|R[2][e[1]])]
 same=sorted((x,y) for x in V for y in V if x<y and x not in R[5][y])
 return E
import networkx as nx
g=nx.Graph(sample(2,2,[(0,0),(1,0),(1,1)]))
print(list(g.degree()))
print(list(g.edges()))
auts=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()); print(len(auts))
orb={tuple(sorted({p[x] for p in auts})) for x in g}
print(orb)
orbe={tuple(sorted({tuple(sorted([p[x],p[y]])) for p in auts})) for x,y in g.edges()}
print(orbe)
