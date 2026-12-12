from mat5 import *
import random, sys

def peel(rows,H,block,last):
    loc = [[] for _ in range(H.bit_length())]
    H = H&~block
    for a in rows:
        if not (a&H):return False
        for i in bits(a&H):
            loc[i].append(a&H)
    deg=[len(r) for r in loc]
    q=[i for i in bits(H) if deg[i]<4]
    if last>=0:
        if deg[last]>4:return False
        q.append(last)
    while q:
        i=q.pop()
        if (H>>i)&1==0:continue
        for a in loc[i]:
            if a&H==a:
                for j in bits(a):
                    deg[j]-=1
                    if deg[j]==3:q.append(j)
        H ^= 1<<i
    return H==0

def choose(g):
    G=prep(g);n=len(g);V=(1<<n)-1
    ares=set()
    for S in independent(G,V):
        H=V^S
        if any((row&S).bit_count()>1 for row in G):continue
        rows=inc(G,S)
        if 0 in rows:continue
        if peel(rows,H,0,-1):return 0,S
        for i in bits(H):
            if not peel(rows,H,0,i):continue
            ares.add('rooted')
            nb=[e^(1<<i) for e in rows if e.bit_count()==2 and e>>i&1]
            for a,b in combinations(nb,2):
                if a|b in rows:continue
                if peel(rows,H,a|b,i):return 1,S
    return 2+(not ares),None
def arrs():
    return [('12-ex',g),('octo',arr(nx.octahedral_graph())), ('C7c',arr(nx.complement(nx.cycle_graph(7)))),
            ('K5',arr(nx.complete_graph(5))),('K44',arr(nx.complete_bipartite_graph(4,4))),
            ('rook',arr(nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_bipartite_graph(3,3))))),
            ('Fano', [[7+(k+j)%7 for j in [0,1,2,4]] for k in range(7)]+[[(k-j)%7 for j in [0,1,2,4]] for k in range(7)])]
if __name__=='__main__':
    for name,q in arrs():
        print(name,choose(q),flush=True)
    r=random.Random(887)
    for n in range(7,int(sys.argv[1])):
        k=Counter()
        sample={}
        for _ in range(25):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            v=choose(arr(d))[0]
            k[v]+=1
            if v>1:sample[v]=nx.to_graph6_bytes(d,header=False).decode().strip()
        print(n,k,sample,flush=True)
