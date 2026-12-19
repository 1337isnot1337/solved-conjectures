"""Exact small-instance checks for the second-split prefix-table checkpoint."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction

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

def check_queries():
    ntests=0
    for m in range(2,6):
        spaces={frozenset(span(B)) for d in range(1,m+1)
                for B in combinations(range(1,1<<m),d)}
        for W in spaces:
            seen=set()
            expected=set()
            for j in range(1,m+1):
                prev={prefix(w,j-1) for w in W}
                if len({prefix(w,j) for w in W})>len(prev):
                    expected |= {(j,u) for u in prev-{0}}
            for a,b in combinations(W-{0},2):
                seen.add(key(a,b))
            assert seen == expected
            assert len(seen) == len(W)-len(W).bit_length()
            ntests+=1
    return ntests

def check_graph_cliques():
    m=3
    edges=list(combinations(range(1,m+1),2))
    triples=[(set(t),key(t[0]^t[1],t[0]^t[2])) for t in combinations(range(1<<m),3)]
    tests=0
    for bits in product(range(2),repeat=len(edges)):
        g=dict(zip(edges,bits))
        s=max(len(V) for size in range(1,m+1) for V in combinations(range(1,m+1),size)
              if len({g[e] for e in combinations(V,2)})<=1)
        for p in range(2):
            s_p=max(len(V) for size in range(1,m+1) for V in combinations(range(1,m+1),size)
                    if all(g[e]==p for e in combinations(V,2)))
            maxi=0
            for mask in range(1,1<<(1<<m)):
                S={x for x in range(1<<m) if mask>>x&1}
                if all(g[( (u & -u).bit_length(),j)]==p for T,(j,u) in triples if T<=S):
                    maxi=max(maxi,len(S))
                tests+=1
            assert maxi==1<<s_p and s_p<=s
    return tests

def check_moments():
    tests=0
    for r,b in product(range(1,4),range(1,4)):
        maps=list(product(range(1<<b), repeat=r))
        N=1<<r
        def graph(rows):
            return frozenset((v, value(rows,v)) for v in range(1,N))
        def value(rows,v):
            out=0
            for i,w in enumerate(rows):
                if v>>i&1:
                    out^=w
            return out
        nullity=Counter(r-(len(span(rows)).bit_length()-1) for rows in maps)
        numerator=0
        for S,T in product(map(graph,maps),repeat=2):
            exponent=len(S&T)
            numerator+=1<<exponent
            assert (exponent+1)&exponent==0
            tests+=1
        assert Fraction(numerator,len(maps)**2)==sum(
                Fraction(count,len(maps))*(1<<((1<<h)-1)) for h,count in nullity.items())
    return tests

if __name__=='__main__':
    print('subspace query checks:', check_queries())
    print('pivot graph clique tests:',check_graph_cliques())
    print('ordered map-pair moment checks:',check_moments())
