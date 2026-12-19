"""Measure simple equal-distance tail exchanges in Walecki path packings."""
from test_full_donor_stars import common_endpoint_paths
from itertools import combinations

def ordered(p,m):
    adj={}
    for u,v in p:
        adj.setdefault(u,set()).add(v); adj.setdefault(v,set()).add(u)
    out=[m-1]
    while out[-1]!=0:
        (v,)=adj[out[-1]]-set(out[-2:-1])
        out.append(v)
    return out

def switches(m):
    old=[ordered(es,m) for es in common_endpoint_paths(m)]
    out=[]
    for i,j in combinations(range(len(old)),2):
        for a,b in ((old[i],old[j]),(old[i][::-1],old[j][::-1])):
            for pos in range(1,min(len(a),len(b))-1):
                if a[pos]!=b[pos]: continue
                c=a[:pos]+b[pos:]
                d=b[:pos]+a[pos:]
                if len(c)==len(set(c)) and len(d)==len(set(d)):
                    out.append((i,j,pos,a[pos],a[0]))
    return out

def check(m):
    ps = {len(es): ordered(es,m) for es in common_endpoint_paths(m)}
    q = m - 1
    def edges(p):
        return {frozenset((u,v)) for u,v in zip(p,p[1:])}
    for e,p in ps.items():
        raw = [i//2 if i%2==0 else e-1-i//2 for i in range(e)]
        sign = 1 if e%2==0 else -1
        assert p[::-1] == [sign*i%q for i in raw] + [q]
    degrees = [0]*m
    for e in range(1,(m+1)//2):
        E=m-e
        p,r=ps[e],ps[E]
        assert set(p)&set(r)=={0,q}
        if e>1:
            a,b=p[1],r[-2]
            u,v=p[1:]+[b],[a]+r[:-1]
            assert len(u)==len(set(u))==len(p)
            assert len(v)==len(set(v))==len(r)
            assert edges(u).isdisjoint(edges(v))
            assert edges(u)|edges(v)==edges(p)|edges(r)
        else:
            u,v=p,r
        for path in (u,v):
            degrees[path[0]]+=1
            degrees[path[-1]]+=1
    assert degrees[0]==degrees[q]==2 and max(degrees)<=4
    assert not switches(m)

if __name__=='__main__':
    for m in range(3,100,2):
        check(m)
    print('PASS: 49 odd orders 3..99; signed itineraries, complementary')
    print('pairing and resplitting, endpoint bound, no equal-distance swaps.')
