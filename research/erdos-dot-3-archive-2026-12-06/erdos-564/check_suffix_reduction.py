"""Checks for suffix reduction, linear masks and bad suffixes."""
from itertools import combinations
from random import Random


def prefix(v, width):
    return v & ((1 << width) - 1)

def span(basis):
    out = {0}
    for v in basis:
        out |= {u ^ v for u in out}
    return out

def key(a,b):
    for j in range(2, max(a,b).bit_length()+1):
        u,v = prefix(a,j), prefix(b,j)
        if u and v and u != v:
            lines = {prefix(a,j-1), prefix(b,j-1), prefix(a^b,j-1)} - {0}
            assert len(lines) == 1
            return j, lines.pop()
    raise AssertionError((a,b))

def mask_builder(m, preferred):
    rows = {}
    kept = []
    for j in range(m, 0, -1):
        if j not in preferred or j in rows:
            continue
        kept.append(j)
        for v in preferred[j]:
            assert v < 1 << (j-1)
            while v and v.bit_length() in rows:
                v ^= rows[v.bit_length()]
            if v:
                p = v.bit_length()
                assert p < j
                rows[p] = v
    def fill(i):
        x = 1 << (i-1)
        for p, v in sorted(rows.items()):
            if ((v ^ (1 << (p-1))) & x).bit_count() % 2:
                x |= 1 << (p-1)
        return x
    return kept, [fill(i) for i in kept]

def suffix_key(a, b):
    a,b,c=sorted((a,b,a^b),key=lambda x:(x & -x).bit_length())
    j=(c&-c).bit_length()
    u=prefix(a,j-1)
    assert u and prefix(b,j-1)==u
    return j,u,c

def subsets(r):
    r=list(r)
    for k in range(1,len(r)+1):
        yield from combinations(r,k)

def bits(x):
    return (x & -x).bit_length()

def exact(m):
    q=1<<m
    H=list(range(0,q,2))
    def required(vertices, arity, key):
        largest={}
        for A in subsets(vertices):
            mask=0
            for edge in combinations(A,arity):
                mask|=1<<((key(*edge)>>1)-1)
            largest[mask]=max(largest.get(mask,0),len(A))
        return largest
    pairs=required(H,2,lambda x,y:x^y)
    triples=required(range(q),3,lambda x,y,z:suffix_key(x^y,x^z)[2])
    n=0
    for label in range(1<<(len(H)-1)):
        for c in range(2):
            allowed=label if c else label^((1<<(len(H)-1))-1)
            pair=max(n for mask,n in pairs.items() if mask&~allowed==0)
            triple=max(n for mask,n in triples.items() if mask&~allowed==0)
            assert triple==2*pair
            n+=1
    return n

def check_mixed():
    rng=Random(564)
    tests=0
    for _ in range(128):
        m=rng.choice([4,5,6,7])
        masks={j:[rng.randrange(1<<(j-1)) for _ in range(rng.randrange(4))]
               for j in range(1,m+1)}
        keys=list(range(1,1<<m))
        exceptions=set(rng.sample(keys,rng.randrange(5)))
        h={x:rng.randrange(2) for x in keys}
        J,B=mask_builder(m,masks)
        assert len(J)*4>=m
        W=span(B)
        i=min(J)
        H=sorted(w for w in W if not (w>>(i-1)&1))
        t=next(w for w in B if bits(w)==i)
        assert t in W and t not in H
        def check(S,c):
            for x,y,z in combinations(S,3):
                j,u,v=suffix_key(x^y,x^z)
                assert v not in exceptions and h[v]==c
                assert all(not ((row&u).bit_count()&1) for row in masks[j])
        for c in range(2):
            for A in subsets(H):
                if all(x^y not in exceptions and h[x^y]==c for x,y in combinations(A,2)):
                    check(A+tuple(a^t for a in A),c)
                    tests+=1
    return tests

def joint_queries():
    n=0
    for m in range(1,6):
        Ws={frozenset(span(B)) for d in range(m+1)
            for B in combinations(range(1,1<<m),d)}
        for W in Ws:
            d=len(W).bit_length()-1
            if not d:
                continue
            assert len({suffix_key(a,b) for a,b in combinations(W-{0},2)})==(d-2)*(1<<(d-1))+1
            for U in Ws:
                if not U<=W or len(U)==1:
                    continue
                # Separately verify the universal overlap bound in the
                # standard ambient coordinate system.
                h=len(U).bit_length()-1
                Q=sum((1<<(bits(x)-1))-1 for x in U-{0})
                assert Q<=h*(1<<(m-1))-((1<<h)-1)
            n+=1
    return n

def check_joint_overlap():
    from itertools import product
    d,b=3,2
    maps=list(product(range(1<<b),repeat=d))
    def table(rows):
        W=span([(1<<i)|(row<<d) for i,row in enumerate(rows)])
        return {suffix_key(x,y) for x,y in combinations(W-{0},2)}
    tables=list(map(table,maps))
    n=0
    for i,j in product(range(len(maps)),repeat=2):
        diff=span([(1<<k)|((v^w)<<d) for k,(v,w) in enumerate(zip(maps[i],maps[j]))])
        U={x for x in diff if x<1<<d}
        expected=sum((1<<(bits(x)-1))-1 for x in U-{0})
        assert len(tables[i]&tables[j])==expected
        n+=1
    return n

if __name__=='__main__':
    print('pure suffix color trials:',sum(exact(m) for m in range(1,5)))
    print('mixed/exceptional doubling trials:',check_mixed())
    print('joint query-count tests:',joint_queries())
    print('ordered graph-map overlap tests:',check_joint_overlap())
