import networkx as nx
from p5diag import *
from itertools import combinations, product
from collections import Counter

def prep(g):
    return [sum(1<<j for j in a) for a in g]

def bits(x):
    while x:
        j=(x&-x).bit_length()-1
        yield j
        x &= x-1

def independent(G, A, S=0):
    yield S
    while A:
        i=A.bit_length()-1
        A ^= 1<<i
        yield from independent(G,A&~G[i],S|1<<i)

def solve(rows,n):
    d={}
    for x in rows:
        y=1
        while x:
            i=x.bit_length()-1
            if i not in d:
                d[i]=(x,y)
                break
            r,s=d[i]
            x^=r
            y^=s
        else:
            if y:return
    def rec(k,v):
        if k==n:
            yield v
            return
        if k in d:
            row,y=d[k]
            yield from rec(k+1,v|((y^((row&v).bit_count()&1))<<k))
        else:
            yield from rec(k+1,v)
            yield from rec(k+1,v|1<<k)
    yield from rec(0,0)

def bip(G,m):
    A=B=0
    for k in bits(m):
        if 1<<k & (A|B):continue
        M=1<<k
        while M:
            if B&M:return False
            A |= M
            M=spread(G,M)&m
            if A&M:return False
            M &= ~B
            B |= M
            M=spread(G,M)&m
            if B&M:return False
            M &= ~A
    return True

def spread(G,m):
    x=0
    for j in bits(m):
        x |= G[j]
    return x

def criterion(g):
    G=prep(g);n=len(g);V=(1<<n)-1
    kinds={}
    for S in independent(G,V):
        H=V^S
        maximal=spread(G,S)==H
        if maximal and kinds.get("max"):continue
        if not maximal and kinds.get("any"):continue
        U=[a&H for a in G if (a&S).bit_count()%2==0]
        if 0 in U:continue
        if maximal:kinds.setdefault("max0",S)
        kinds.setdefault("any0",S)
        for z in solve(U,n):
            if z&S:continue
            kinds.setdefault("linear",S)
            if maximal:kinds.setdefault("linearmax",S)
            if bip(G,z) and bip(G,H^z):
                if maximal:kinds["max"]=(S,z)
                kinds["any"]=(S,z)
                break
        if kinds.get("max"):break
    return kinds

def arr(g):
    return [list(g[i]) for i in range(len(g))]

if __name__=='__main__':
    for name,G0 in [('12-ex',g),('octo',arr(nx.octahedral_graph())),
            ('K5',arr(nx.complete_graph(5))),('K44',arr(nx.complete_bipartite_graph(4,4))),
            ('rook',arr(nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_bipartite_graph(3,3))))),
            ('Fano', [[7+(k+j)%7 for j in [0,1,2,4]] for k in range(7)]+[[(k-j)%7 for j in [0,1,2,4]] for k in range(7)])]:
        print(name,criterion(G0))
    import random,sys
    r=random.Random(887)
    for n in range(6, int(sys.argv[1])):
        k=Counter()
        sample=None
        for rep in range(120):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d):continue
            if any(len(t)>=4 for t in nx.find_cliques(d)):continue
            q=arr(d)
            acc=criterion(q)
            k.update(acc.keys());k['total']+=1
            if 'any' not in acc and sample is None:sample=q
        print(n,k,repr(sample)[:180],flush=True)
