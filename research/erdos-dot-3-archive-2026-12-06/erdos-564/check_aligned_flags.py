"""Check common flag restriction and the conditional count on small spaces."""
from itertools import combinations, product
from math import prod
from random import Random

def span(basis):
    W={0}
    for v in basis:
        W|={v^u for u in W}
    return W

def shape(order,W):
    U=W
    out=[frozenset(U)]
    for L in order:
        V={x for x in U if not ((x&L).bit_count()&1)}
        if V!=U:
            out.append(frozenset(V))
            U=V
    return tuple(out)

def align(flags,m):
    h=len(flags)
    U=set(range(1<<m))
    chosen=[]
    while len(U)>1:
        chains=[shape(flag,U) for flag in flags]
        def cuts(x):
            return [next(j for j in range(1,len(C)) if x not in C[j]) for C in chains]
        if h==2:
            x=next(x for x in sorted(U-{0}) if cuts(x)==[1,1])
        else:
            x=min(U-{0},key=lambda x:sum(cuts(x)))
        ranks=cuts(x)
        assert sum(ranks)<= (2 if h==2 else 2*h-1)
        chosen.append(x)
        U=set.intersection(*(set(c[r]) for c,r in zip(chains,ranks)))
    W=span(chosen)
    assert len(W)==1<<len(chosen)
    signature={shape(flag,W) for flag in flags}
    assert len(signature)==1
    assert len(chosen)*(2 if h==2 else 2*h-1)>=m
    for a,b in combinations(W-{0},2):
        D={0,a,b,a^b}
        longest={next(iter(C[-2]-{0})) for C in (shape(f,D) for f in flags)}
        assert len(longest)==1
    return len(chosen)

def flags_all(m):
    results={}
    for B in permutations_bases(m):
        f=shape(B,set(range(1<<m)))
        results[f]=B
    assert len(results)==prod((1<<j)-1 for j in range(1,m+1))
    return list(results.values())

def permutations_bases(m):
    def visit(curr):
        if len(curr)==m:
            yield tuple(curr)
            return
        eaten=span(curr)
        for v in range(1,1<<m):
            if v not in eaten:
                yield from visit(curr+[v])
    yield from visit([])

def run():
    flags=flags_all(3)
    for pair in product(flags,repeat=2):
        align(pair,3)
    rng=Random(564)
    for _ in range(180):
        m=rng.randrange(2,9)
        h=rng.randrange(1,8)
        flags=[]
        for _ in range(h):
            row=[]
            for _ in range(m):
                row.append(rng.choice(sorted(set(range(1<<m))-span(row))))
            flags.append(row)
        align(flags,m)
    for m in range(1,5):
        forward=[1<<i for i in range(m)]
        rev=forward[::-1]
        Ws={frozenset(span(B)) for j in range(m+1)
            for B in combinations(range(1,1<<m),j)}
        assert max(len(W).bit_length()-1 for W in Ws if shape(forward,W)==shape(rev,W))==(m+1)//2
    print('exhaustive three-dimensional flag pairs:',441)
    print('seeded multi-flag arrangements:',180)
    print('opposing-coordinate sharpness dimensions: 1–4')

if __name__=='__main__':
    run()
