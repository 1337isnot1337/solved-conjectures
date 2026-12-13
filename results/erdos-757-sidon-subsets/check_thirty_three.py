"""Finite cases for the 33-tau inequality. Run Python 3.12 with assertions."""

from collections import Counter
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import or_
from random import Random

from check_leaf import allowed, bits, degree


def triples(s):
    return tuple(sum(1 << int(i) for i in e) for e in s.split())


SINGLE = triples("012")
TENS = (triples("012 134 235 367 468 479 589"),
        triples("012 134 235 367 468 569 789"))


@cache
def covers(H):
    if not H:
        return 0, {0}
    # Branch on a point covering the first triple.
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


def shadows(H):
    # One bit position per minimum transversal.
    T = sorted(covers(H)[1])
    return {x: int(''.join('1' if c & x else '0' for c in T), 2)
            for x in boundary(H)}


def incompatible(H, p, q):
    return not any(t & p and t & q for t in covers(H)[1])


def two_spokes(H):
    # K=H. Add x with two spokes. If tau is unchanged, minimum
    # transversals of L are exactly those of K hitting both pairs.
    W = boundary(H)
    s = shadows(H)
    d = degree(H)
    P = {pq: s[p] | s[q] for pq in pairs(H, W) for p, q in [tuple(bits(pq))]}
    count = Counter()
    for a, b in combinations(P, 2):
        T = P[a] & P[b]
        if a & b or not T:
            continue
        extra = [v for v in W if d[v]+bool(v & (a | b)) <= 2 and not s[v] & T]
        count[len(extra)] += 1
        assert len(extra) <= 1
    return count


def forks(H):
    # Undo an augmentation pqv, vyw at a leaf w, then check all
    # pairs and all noncubic points of the resulting piece.
    count = Counter()
    D = degree(H)
    for w in [x for x in D if D[x] == 1]:
        e, = [e for e in H if e & w]
        for v in bits(e ^ w):
            if D[v] != 2:
                continue
            K = tuple(f for f in H if not f & v)
            if covers(K)[0]+1 != covers(H)[0]:
                continue
            W = boundary(K)
            s = shadows(K)
            for pq in pairs(K, W):
                p, q = bits(pq)
                Y = [y for y in W if not y & pq and not s[y] & (s[p] | s[q])]
                if Y:
                    assert len(Y) == 1 and s[p] & s[q]
                    count[degree(K)[Y[0]]] += 1
    return count


def special(a, b):
    # Labels 0,1,2 stand for the leaf and its two neighbours.
    return min(a, b) == 0 and max(a, b) in (1, 2)


def labels(profile):
    # Entries give the numbers of contacts in one ten on the three links.
    # -1 absent, 3 other singleton or a choice of two or more contacts.
    choices = [range(4) if n == 1 else [3] if n else [-1] for n in profile]
    for z in product(*choices):
        if z.count(0) > 2 or z.count(1) > 1 or z.count(2) > 1:
            continue
        if z[0] == z[1] == 0:
            continue
        yield z


def three_tens():
    for H in TENS:
        assert {tuple(sorted((p, q))) for p, q in combinations(boundary(H), 2)
                if incompatible(H, p, q)} == {(1, 2), (1, 4)}
        assert degree(H)[1] == 1
    tested = 0
    # The two unordered pairs are interchangeable. Keep all three part labels.
    for a, b in combinations_with_replacement(combinations_with_replacement(range(3), 2), 2):
        for c in combinations_with_replacement(range(3), 3):
            links = a, b, c
            assignments = {q for q in product(*links) if len(set(q)) >= 2}
            if not any(len(set(q)) == 3 for q in assignments):
                continue
            options = [labels([e.count(j) for e in links]) for j in range(3)]
            for T in product(*options):
                tested += 1
                # A member other than x of the unavailable set U must be one
                # of the three special points with room for another incidence.
                U = [[p for p in range(3) if t.count(p) < 1 + (p == 0)] for t in T]
                for q in assignments:
                    double = None
                    if len(set(q)) == 2:
                        double = next(j for j in q if q.count(j) == 2)
                        if special(*(T[double][i] for i in range(3) if q[i] == double)):
                            continue
                    for j in range(3):
                        if j not in q:
                            U[j] = []
                        elif j != double:
                            U[j] = [p for p in U[j] if special(p, T[j][q.index(j)])]
                size = sum(map(len, U))
                if size < 2:
                    continue
                if size == 2 and not any(0 in u and 0 not in t for u, t in zip(U, T)):
                    continue
                # A part without an outer contact cannot cover its links for free.
                assert any(not u and (t.count(-1) >= 2 or t.count(-1) == 1
                                      and not special(*(p for p in t if p >= 0)))
                           for u, t in zip(U, T)), (links, T, U)
    print("Three-ten label assignments", tested)


def normalize(H):
    table = {x: 1 << k for k, x in enumerate(sorted(degree(H)))}
    return tuple(sum(table[x] for x in bits(e)) for e in H)


def first(A, B, split=False):
    n = max(degree(A)).bit_length()
    z = 1 << (n + max(degree(B)).bit_length())
    x = 2*z
    # When the centre is split, the two links can share a contact
    # on the side of y. This contact must have been a leaf.
    for y, a, b in product(boundary(A), repeat=3):
        if y in (a, b) or (a == b and (not split or degree(A)[a] != 1)):
            continue
        if a > b or not incompatible(A, y, a) or not incompatible(A, y, b):
            continue
        for c, d in permutations(boundary(B), 2):
            if not incompatible(B, c, d):
                continue
            J = A + tuple(e << n for e in B)
            J += (z | x | y, (z if split else x) | a | (c << n), x | b | (d << n))
            if allowed(J):
                yield normalize(J)


def second(A, B):
    # One leaf by uniqueness, or by symmetry for a single triple.
    X = next(x for x, d in degree(A).items() if d == 1)
    n = max(degree(A)).bit_length()
    a = reduce(or_, (c for c in covers(A)[1] if c & X))
    for y in boundary(B):
        if not any(incompatible(B, y, r) for r in boundary(B)):
            continue

        def attach(e):
            return ((e & ~y) << n) | (X if e & y else 0)

        H = A + tuple(attach(e) for e in B)
        b = attach(reduce(or_, (c for c in covers(B)[1] if c & y)))
        W = [v for v in boundary(H) if not v & (a | b)]
        z = max(degree(H)) << 1
        u, v = 2*z, 4*z
        for P, Q in combinations(pairs(H, W), 2):
            J = H + (z | u | v, u | P, v | Q)
            if allowed(J):
                yield normalize(J)


def parts():
    yield 'S', SINGLE
    for A, B in product(TENS, repeat=2):
        for H in first(A, B):
            yield 'X', H
        for H in second(A, B):
            yield 'Y', H
        for H in first(A, B, split=True):
            yield 'Z', H


def three_spokes(H):
    # Index edges by bit positions to make deletion cheap.
    d = degree(H)
    W = boundary(H)
    leaves = [x for x in W if d[x] == 1]
    L = sum(leaves)
    E = tuple(tuple(bits(e)) for e in H)
    full = (1 << len(H)) - 1
    incident = {p: sum(1 << j for j, e in enumerate(H) if e & p) for p in d}

    @cache
    def cost(m):
        if m == 0:
            return 0
        return 1 + min(cost(m & ~incident[x]) for x in E[(m & -m).bit_length()-1])

    @cache
    def feasible(pts):
        m = full
        for p in bits(pts):
            m &= ~incident[p]
        return cost(m) == cost(full) - pts.bit_count()

    @cache
    def options(m):
        return [(x, m & ~incident[x]) for x in E[(m & -m).bit_length()-1]
                if cost(m & ~incident[x])+1 == cost(m)]

    # Speedup only. Sample actual minimum transversals by following
    # optimal branches. The exact fallback checks every surviving choice.
    rng = Random(1)
    T = set()
    for _ in range(256):
        m, v = full, 0
        while m:
            x, m = rng.choice(options(m))
            v |= x
        assert v.bit_count() == cost(full) and all(v & e for e in H)
        T.add(v)
    masks = {p: sum(1 << i for i, v in enumerate(T) if p & v) for p in W}
    P = {pq: masks[p] | masks[q] for pq in pairs(H, W) for p, q in [tuple(bits(pq))]}
    count = missed = 0
    root = max(d) << 1
    for a in P:
        if not a & leaves[0]:
            continue
        for b, c in combinations([p for p in P if not p & a], 2):
            if b & c or L & ~(a | b | c):
                continue
            count += 1
            if P[a] & P[b] & P[c]:
                continue
            if any(feasible(p | q | u) for p in bits(a) for q in bits(b) for u in bits(c)):
                continue
            K = H + (a | root, b | root, c | root)
            assert not allowed(K), (H, K)
            missed += 1
    s = 8*len(d) + 7*len(H) + 4 - 33*cost(full)
    for fn in (cost, feasible, options):
        fn.cache_clear()
    return s, count, missed


if __name__ == "__main__":
    three_tens()
    types, two, fork, total, pairs_checked = (Counter() for _ in range(5))
    for H in TENS:
        two.update(two_spokes(H))
        fork.update(forks(H))
    for family, H in parts():
        types[family] += 1
        assert covers(H)[0] == (1 if family == 'S' else 9)
        if family in 'XY':
            assert sum(d == 1 for d in degree(H).values()) == 1
        if family == "Z":
            assert min(degree(H).values()) == 2
        if family != 'Z':
            two.update(two_spokes(H))
            fork.update(forks(H))
            if family != 'S':
                s, count, missed = three_spokes(H)
                assert s == 2
                pairs_checked[22] += count
                total[22, missed] += 1
        for G in TENS:
            orders = [(G, H)] if family == 'Z' else [(G, H), (H, G)]
            for A, B in orders:
                for build in (first, second):
                    for J in build(A, B):
                        s, count, missed = three_spokes(J)
                        assert s == 3
                        n = len(degree(J))
                        pairs_checked[n] += count
                        total[n, missed] += 1
        covers.cache_clear()
    assert types == {'S': 1, 'X': 16, 'Y': 16, 'Z': 48}
    assert two == {0: 68743, 1: 184} and fork == {1: 43, 2: 16}
    assert total == {(22, 0): 32, (34, 0): 800, (15, 2): 44, (15, 0): 28}
    assert pairs_checked == {15: 96428, 22: 386827, 34: 103397226}
    print("Parts", types, "Two spokes", two, "Forks", fork)
    print("Three-spoke tests by order", pairs_checked)
    print("Input order and triples missing a minimum transversal", total)
