
from itertools import combinations,product
from collections import Counter
def adjof(edges):
    adj={}
    for a,b in edges:
        if b in adj.get(a,()):return None
        adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    return adj
def witness(adj):
    def go(v,p):
        for w in sorted(adj[v]):
            if w==p[0] and len(p) in (4,8,16):return p
            if w>p[0] and w not in p and len(p)<16:
                q=go(w,p+[w])
                if q:return q
    for a in sorted(adj):
        p=go(a,[a])
        if p:return p
    return None

def data(adj,sites):
    def pm(xs):
        if not xs:return True
        a=min(xs)
        return any(pm(xs-{a,b}) for b in adj[a]&xs)
    results={}
    for a,b in combinations(dict.fromkeys(sites),2):
        ret={}
        def visit(x,p):
            if x==b:
                n=len(p)-1
                ret[n]=ret.get(n,False) or pm(set(adj)-set(p))
                return
            for y in adj[x]-set(p):visit(y,p+[y])
        visit(a,[a])
        results[a+b]=sorted(ret.items())
    return results


base=[('A','o'),('o','B'),('A','v'),('B','e'),('e','f'),('f','v'),('v','T'),('B','z'),('T','z'),('z','X'),('X','s'),('s','W')]
def process(edges,slots,dep=0):
    adj=adjof(edges)
    cyc=witness(adj)
    print(' '*dep,slots,data(adj,slots), 'cycle:',cyc)
    assert cyc is None
    if cyc:return
    rall=data(adj,slots)
    os=[]
    for ab,ret in rall.items():
        if not set([x for x,_ in ret])&{2,6}:
            os.append(ab)
    print(' '*dep,'doubles:',os)
    assert os==[['TW'],['Xk'],[]][dep]
    if dep>=4:return
    for k in os:
        a,b=k; z,w='jklmnpqrst'[2*dep:2*dep+2]
        remaining=list(slots);remaining.remove(a);remaining.remove(b)
        process(edges+[(a,z),(b,z),(z,w)],''.join(remaining)+w+w,dep+1)
process(base,'ATXWW')
