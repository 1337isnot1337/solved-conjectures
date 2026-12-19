from collections import Counter
from fractions import Fraction
from itertools import combinations
from check_port_substitution import graph, comps

def spider(p,m):
    hubs=range(p)
    b=lambda i:p+2*i
    a=lambda i:p+2*i+1
    E=list(combinations([*hubs,*(b(i) for i in range(m))],2))
    E.extend((a(i),b(i)) for i in range(m))
    E.extend((u,a(i)) for u in hubs for i in range(m))
    return graph(p+2*m,E)

def witness(p,m,k):
    assert m<=2*p*k
    a=lambda i:p+2*i+1
    b=lambda i:p+2*i
    e=Counter()
    def put(u,v,n=1):
        if n:
            assert u!=v and n>0
            e[tuple(sorted((u,v)))]+=n
    q=min(k,m) if p==1 else k
    links=([(0,0)]*q if p==1 else [(0,1)]*(2*k) if p==2
           else [(i,(i+1)%p) for _ in range(k) for i in range(p)])
    groups=[[] for _ in links]
    if p==1:
        for i in range(m):groups[i%q].append(i)
    else:
        for i in range(m):groups[i//2].append(i)
    for (u,v),g in zip(links,groups):
        mid=([a(g[0]),b(g[0])] if len(g)==1 else
             [a(g[0]),b(g[0]),b(g[1]),a(g[1])] if len(g)==2 else [])
        walk=[u,*mid,v]
        for x,y in zip(walk,walk[1:]):put(x,y)
    for i in range(m):put(a(i),b(i),2*q-2)
    if q<k:
        put(0,a(0),k-q);put(0,b(0),k-q);put(a(0),b(0),k-q)
        for i in range(1,m):put(a(i),b(i),2*(k-q))
    return e

def check():
    cut_cases=walk_cases=0
    for p in range(1,5):
        for m in range(2,7):
            G=spider(p,m)
            full=(1<<len(G))-1
            vals=[]
            for s in range(full+1):
                c=len(comps(G,full^s))
                if c>=2:vals.append(Fraction(s.bit_count(),c))
            assert min(vals)==1+Fraction(p-1,m)
            cut_cases+=1

    for p in range(1,8):
        for k in range(1,8):
            for m in range(2,2*p*k+1):
                G=spider(p,m)
                W=witness(p,m,k)
                deg=[0]*len(G)
                for (u,v),amt in W.items():
                    assert G[u]>>v&1 and amt>0
                    deg[u]+=amt;deg[v]+=amt
                assert set(deg)=={2*k}
                assert len(comps(graph(len(G),W),(1<<len(G))-1))==1
                walk_cases+=1
    print('Exact split-graph cut comparisons:',cut_cases,'; connected exact-walk witnesses:',walk_cases)

if __name__=='__main__':check()
