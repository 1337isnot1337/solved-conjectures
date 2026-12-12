"""Finite cases for the 13/24 bound. Run with Python 3.12 and assertions."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

from check_leaf import allowed, bits, degree, minimum_covers


def triples(s):
    return tuple(sum(1 << int(i) for i in e) for e in s.split())


SMALL = (triples("012"), triples("012 134 235 367 468 479 589"),
         triples("012 134 235 367 468 569 789"))


def shift(H, k):
    return tuple(e << k for e in H)


@lru_cache(None)
def covers(H):
    if not H:
        return 0, {0}
    # Branch on the point covering the first triple.
    value, best = len(H) + 1, set()
    for x in bits(H[0]):
        t, opts = covers(tuple(e for e in H if not e & x))
        if t + 1 < value:
            value, best = t + 1, set()
        if t + 1 == value:
            best.update(opt | x for opt in opts)
    return value, best


def pairs(H, points):
    for a, b in combinations(points, 2):
        if not any(e & a and e & b for e in H):
            yield a | b


def boundary(H):
    return [x for x, d in degree(H).items() if d < 3]


def check_fork():
    # The two-spoke test at slack two gives a ten-point system
    # with two edges removed. Check all labelled removals.
    seen = 0
    for A in SMALL[1:]:
        D = degree(A)
        leaf, = [x for x in D if D[x] == 1]
        e, = [e for e in A if e & leaf]
        for w in bits(e ^ leaf):
            H = tuple(f for f in A if not f & w)
            k, T = minimum_covers(H)
            assert k == 3
            assert set(T) == covers(H)[1]
            W = boundary(H)
            for pq in pairs(H, W):
                p, q = bits(pq)
                Y = [y for y in W if y not in (p, q)
                     and not any(t & y and t & pq for t in T)]
                if Y:
                    assert len(Y) == 1 and degree(H)[Y[0]] == 1
                    assert any((t & pq) == pq for t in T)
                    seen += 1
    assert seen == 11
    print("Nonadjacent forks checked", seen)


def joined():
    # Glue at a leaf of the first piece. Its label is
    # fixed by the unique leaf or by symmetry of a triple.
    for A, B in product(SMALL, repeat=2):
        leaf = next(x for x, d in degree(A).items() if d == 1)
        for y in boundary(B):
            H = A + tuple(((e & ~y) << len(degree(A))) | (leaf if e & y else 0)
                          for e in B)
            assert allowed(H)
            yield H


def second_case():
    for H in joined():
        D = degree(H)
        if len(D) - len(H) < 4:
            continue
        k, T = covers(H)
        if 6*len(D) + 5*len(H) + 1 - 24*k != 17:
            continue
        U = [v for v in boundary(H) if not any(t & v for t in T)]
        z = max(D) << 1
        u, v = 2*z, 4*z
        for P, Q in combinations(pairs(H, U), 2):
            J = H + (z | u | v, u | P, v | Q)
            if allowed(J):
                yield J


def incompatible(H, p, q):
    return not any(t & p and t & q for t in covers(H)[1])


def first_case():
    for A, B0 in product(SMALL, repeat=2):
        B = shift(B0, len(degree(A)))
        if len(degree(A+B)) - len(A+B) < 5:
            continue
        z = max(degree(B)) << 1
        x = 2*z
        for y, a, b in permutations(boundary(A), 3):
            if a > b or not (incompatible(A, y, a) and incompatible(A, y, b)):
                continue
            for c, d in permutations(boundary(B), 2):
                if not incompatible(B, c, d):
                    continue
                J = A + B + (z | x | y, x | a | c, x | b | d)
                if allowed(J):
                    yield J


def extensions(J):
    d = degree(J)
    k, T = covers(J)
    if 6*len(d) + 5*len(J) + 1 - 24*k != 2:
        return
    W = boundary(J)
    leaves = sum(p for p in W if d[p] == 1)
    P = list(pairs(J, W))
    # One bit per minimum cover indicates whether the pair is hit.
    shadow = {p: sum(1 << i for i, t in enumerate(T) if t & p) for p in P}
    count = 0
    for a, b, c in combinations(P, 3):
        if (a | b | c).bit_count() < 6 or leaves & ~(a | b | c):
            continue
        if shadow[a] & shadow[b] & shadow[c]:
            continue
        x = max(d) << 1
        H = J + (x | a, x | b, x | c)
        count += 1
        assert not allowed(H), (J, H, k, len(T))
    return count


if __name__ == "__main__":
    check_fork()
    for build, hits in ((first_case, 24), (second_case, 20)):
        total = Counter()
        for J in build():
            q = extensions(J)
            total[len(degree(J)), q] += 1
        assert total == {(15, 2): hits, (15, 0): 36 - hits, (22, 0): 16}
        print(build.__name__, total)
        covers.cache_clear()
