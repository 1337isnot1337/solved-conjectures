from collect import *
import networkx as nx
from small import Hlist
from check_thirty_three import bits,degree
def ext(H,t):
    D=de(H)
    L=sorted([x for x in D if D[x]==3])
    Z=[]
    def rec(i,I,H):
        if i==len(L):
            if (2*len(I)+2*len(H)-2*t)>len(H):return
            G=nx.Graph()
            G.add_nodes_from(H)
            G.add_edges_from((e,f) for e,f in combinations(H,2) if e&f)
            M=nx.max_weight_matching(G,maxcardinality=True)
            if len(I)+len(H)-len(M)!=t:return
            W={e for e in H if len(nx.max_weight_matching(nx.subgraph_view(G, filter_node=lambda v:v!=e),maxcardinality=True))==len(M)}
            A={e for f in W for e in G[f]}-W
            C=H-A-W
            Z.append((len(I),len(H)-2*len(M),tuple(sorted(map(len,co(W)))),len(A),len(C),sum(d==3 for d in de(H).values()),I))
            return
        x=L[i]
        R=frozenset(e for e in H if x not in e)
        rec(i+1,I,H)
        if len(R)==len(H)-3:rec(i+1,I|{x},R)
    rec(0,set(),H)
    return Z
if __name__=='__main__':
    for n,m,t,k,K in Hlist(0):
        if max(degree(K).values())>3:continue
        H=frozenset(frozenset(bits(e)) for e in K)
        Z=ext(H,t)
        print(n,Counter(z[:-1] for z in Z))
