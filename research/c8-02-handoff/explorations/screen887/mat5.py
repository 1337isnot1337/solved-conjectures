from par import *
import itertools
def inc(G, S):
    H=((1<<len(G))-1)^S
    rows=set()
    for i,a in enumerate(G):
        if H & (1<<i):
            rows.update((1<<i)|(1<<j) for j in bits(a&H))
        t=a&H
        if t.bit_count()%2==0:
            rows.add(t)
    return rows

def rank(rows,cons=False):
    d={}
    for x in rows:
        y=1
        while x:
            i=x.bit_length()-1
            if i not in d:
                d[i]=(x,y)
                break
            r,s=d[i]
            x ^=r
            y ^=s
        else:
            if y and cons:return -1
    return len(d)
def nonzero(rows, H):
    v=tuple(bits(H))[1:]
    if 0 in rows:return None
    for t in range(1<<len(v)):
        z=sum(1<<v[j] for j in bits(t))
        s=[a for a in rows if (z&a).bit_count()%2==0]
        if rank(s,True)>=0:
            return (z,s)
def canv(g,sel=True):
    G=prep(g);n=len(g)
    vs=(1<<n)-1
    cap=[]
    for S in independent(G,vs):
        rows=inc(G,S)
        if 0 in rows:continue
        r=len(rows)-2*rank(rows)
        cap.append((r,S,rows))
    cap.sort()
    for d,S,rows in cap:
        if not sel:return d
        out=nonzero(rows,vs^S)
        if out is not None:return d,S,out[0],len(out[1])
    return 'FAIL'
if __name__=='__main__':
    import random
    r=random.Random(887)
    for name,G0 in [('12-ex',g),('octo',arr(nx.octahedral_graph())), ('C7c',arr(nx.complement(nx.cycle_graph(7)))),
            ('K5',arr(nx.complete_graph(5))),('K44',arr(nx.complete_bipartite_graph(4,4))),
            ('rook',arr(nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_bipartite_graph(3,3))))),
            ('Fano', [[7+(k+j)%7 for j in [0,1,2,4]] for k in range(7)]+[[(k-j)%7 for j in [0,1,2,4]] for k in range(7)])]:
        print(name,canv(G0,False),canv(G0),flush=True)
    for n in range(7,20):
        k=Counter()
        err=0
        for _ in range(80):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            q=arr(d)
            j=canv(q,False)
            k[j]+=1
            if n<=11:
                y=canv(q)
                if y=='FAIL':err+=1
        print(n,k,err,flush=True)
