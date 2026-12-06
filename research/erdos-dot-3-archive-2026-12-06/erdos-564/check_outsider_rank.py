"""Finite checks of the typed-rank weighted binomial bound."""
from functools import cache
from math import comb
from random import Random
from check_two_node_iid import lca


def structural_rank(m, full, ty):
    @cache
    def rec(S):
        if len(S) <= 1:
            return len(S)-1
        d,p = lca(S[0],S[-1],m)
        t = (2*p+1) << (m-d-1)
        L,R = tuple(x for x in S if x<t),tuple(x for x in S if x>=t)
        best = []
        for side,T in enumerate((L,R)):
            fibers = {}
            for x in T:
                fibers.setdefault(ty[(d,p,side,x)],[]).append(x)
            best.append(max(rec(tuple(F)) for F in fibers.values()))
        return max(rec(L),rec(R),1+min(best))
    return rec(full)


def as_complete(m,T,ty):
    if len(T)<=1:
        return bool(T)
    d,p = lca(T[0],T[-1],m)
    b = (2*p+1) << (m-d-1)
    L,R = [x for x in T if x<b],[x for x in T if x>=b]
    if len(L)!=len(R):
        return False
    for side,C in enumerate((L,R)):
        if len({ty[(d,p,side,x)] for x in C}) > 1 or not as_complete(m,C,ty):
            return False
    return True


def compare(m,Q,ty):
    X = tuple(range(1 << m))
    n = len(X)
    ranks = [0]*(1 << n)
    for bits in range(1,1 << n):
        S = tuple(x for x in X if bits >> x & 1)
        h = structural_rank(m,S,ty)
        assert len(S) <= sum(comb(m,i)*Q**i for i in range(h+1))
        direct = [0]
        if len(S).bit_count()==1 and as_complete(m,S,ty):
            direct.append(len(S).bit_length()-1)
        direct.extend(ranks[bits ^ (1 << x)] for x in S)
        ranks[bits] = max(direct)
        assert h == ranks[bits]


def keys(m):
    for d in range(m):
        for x in range(1 << m):
            yield d,x >> (m-d), x >> (m-d-1) & 1,x


if __name__ == "__main__":
    for a in range(1 << 8):
        compare(2,2,{k:a >> i & 1 for i,k in enumerate(keys(2))})
    rng = Random(564)
    for Q in (2,3,4):
        for _ in range(60):
            compare(3,Q,{k:rng.randrange(Q) for k in keys(3)})
    for m in range(1,9):
        for r in range(m+1):
            ty = {}
            for d,p,b,x in keys(m):
                k = min(r,m-d-1)
                ty[d,p,b,x] = (x >> (m-d-1-k)) & ((1 << k)-1)
            assert structural_rank(m,tuple(range(1 << m)),ty) == (m+r)//(r+1)
    print("256 exhaustive tables, 180 random tables, 44 bit-window cases")
