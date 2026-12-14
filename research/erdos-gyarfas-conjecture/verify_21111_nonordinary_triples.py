from itertools import combinations
base=[('A','o'),('o','B'),('A','v'),('B','e'),('e','f'),('f','v'),('v','T'),('T','s'),('s','W')]

from itertools import product
from collections import Counter
def graphedges(extra):return base+extra
cases={
 'base':([], 'ABTWW'),
 'AW':([('A','z'),('W','z'),('z','X')], 'BTWXX'),
 'BT':([('B','z'),('T','z'),('z','X')], 'AWWXX'),
 'AW+TX':([('A','z'),('W','z'),('z','X'),('T','p'),('X','p'),('p','Y')], 'BWXYY'),
 'BT+WX':([('B','z'),('T','z'),('z','X'),('W','p'),('X','p'),('p','Y')], 'AWXYY')
}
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

expected={'base':(15,2),'AW':(15,0),'BT':(7,0),'AW+TX':(15,0),'BT+WX':(15,0)}
for name,(links,slots) in cases.items():
    c=Counter()
    seen=set()
    for ss in combinations(range(5),3):
        for i in range(3):
            ts=tuple((slots[j],'s1' if k==i else 's0') for k,j in enumerate(ss))
            rem=tuple(slots[j] for j in range(5) if j not in ss)
            key=(tuple(sorted(ts)),rem)
            if key in seen:continue
            seen.add(key)
            adj=adjof(base+links+[('s0','sc'),('s1','sc')]+list(ts))
            if adj is None:continue
            c['candidate']+=1
            wit=witness(adj)
            if wit:
                c[len(wit)]+=1
            else:
                c['survive']+=1
                aj=adjof(base+links+[('s0','sc'),('s1','sc'),('s1','Z')]+list(ts))
                print(name,key,data(aj,rem+('Z','Z')))
    print(name,c)
    assert (c['candidate'],c['survive'])==expected[name]
