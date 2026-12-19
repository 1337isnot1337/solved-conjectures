"""Checks for simultaneous alignment and injective suffix tuples."""
from itertools import combinations
from random import Random
from math import prod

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

def parity(a): return a.bit_count()&1

def dual_reps(flags,m):
    reps=[]
    seen=set()
    E={0}
    for i,F in enumerate(flags):
        if F[0] not in E:
            reps.append(F[0]); seen.add(i)
            E=span(reps)
    for i,F in enumerate(flags):
        if i not in seen:
            L=next(L for L in F if L not in E)
            assert F[F.index(L)]==L and all(z in E for z in F[:F.index(L)])
            reps.append(L)
            E=span(reps)
    assert len(E)==1<<len(flags)
    K={x for x in range(1<<m) if not any(parity(x&L) for L in reps)}
    C={x for x in range(1<<m) if all(parity(x&L) for L in reps)}
    return K,C

def sig(D,flags):
    return tuple(next(iter(shape(F,D)[-2]-{0})) for F in flags)

def test_coset(flags,m):
    K,C=dual_reps(flags,m)
    assert len(K)==len(C)==1<<(m-len(flags))
    n=0
    for y in K-{0}:
        planes={frozenset((0,x,y,x^y)) for x in C}
        assert len(planes)==len(C)//2
        for D in planes:
            assert sig(D,flags)==(y,)*len(flags)
            n+=1
    return n

def test_capacities(m):
    basis=[1<<i for i in range(m)]
    F=[(x,basis[-1],*[y for y in basis[:-1] if y!=x]) for x in basis[:-1]]
    G=[(x,*[y for y in basis if y!=x]) for x in basis]
    Ds={frozenset((0,a,b,a^b)) for a,b in combinations(range(1,1<<m),2)}
    patterns={sig(D,F) for D in Ds}
    assert len(Ds)==len(patterns)
    assert sum(len(set(S))==1 for S in patterns)==1
    assert all(len(set(sig(D,G)))>=2 for D in Ds)
    return len(Ds)

def test_sharp(m,h):
    basis=[1<<i for i in range(m)]
    F=[tuple(basis[i::h]+[x for j,x in enumerate(basis) if j%h!=i]) for i in range(h)]
    Ws={frozenset(span(B)) for d in range(m+1) for B in combinations(range(1,1<<m),d)}
    assert max(len(W).bit_length()-1 for W in Ws if len({shape(f,W) for f in F})==1)==(m+h-1)//h

if __name__=='__main__':
    rng=Random(564)
    n=sum(test_coset((a,b),3) for a in flags_all(3) for b in flags_all(3))
    for _ in range(250):
        m=rng.randrange(2,9)
        F=[]
        for _ in range(rng.randrange(1,m+1)):
            B=[]
            while len(B)<m:
                B.append(rng.choice(sorted(set(range(1<<m))-span(B))))
            F.append(B)
        n+=test_coset(F,m)
    cap=sum(test_capacities(m) for m in range(2,9))
    for m in range(1,5):
        for h in range(1,m+2):
            test_sharp(m,h)
    print('forced unanimous-plane checks:', n)
    print('explicit encoding plane checks:', cap)
    print('exhaustive coordinate-block sharpness cases:',14)
