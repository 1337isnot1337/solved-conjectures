"""A separate graph check of the counts for individual switches.

Run python3 -IB switched_columns.py in this directory.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

previous = run_path(str(Path(__file__).resolve().with_name("prisms.py")))
normal, tests = previous["normal"], previous["tests"]
Z, T, V = range(11), range(3), range(34)
BASE = "edjkedfjhciggfbfhjkgkhaacaiibbdcel"
P = [ord(x)-ord("a") for x in BASE]


def switched(j, a, b, c, d):
    """Interchange the edges on the six specified vertices."""
    m = list(normal(j, a, (c-b) % 11))
    n = list(normal((j+1) % 3, b, (a-c) % 11))
    side = {11*((j+h) % 3)+(x+t) % 11
            for h, x in enumerate((a, b, c)) for t in (d, -d)}
    for x in side:
        assert m[x] in side and n[x] in side
        m[x], n[x] = n[x], m[x]
    assert all(x != r[x] and r[r[x]] == x for r in (m, n) for x in V)
    return m, n


def rates():
    assert sorted(P) == [i//3 for i in V]
    ordinary = {v: normal(*v) for v in product(T, Z, Z)}
    assert [v for v, m in ordinary.items() if not tests["success"](P, m)] == [(2, 0, 4)]
    pool = set(ordinary.values())
    assert len(pool) == 363
    totals = []
    for j in T:
        loss = [0, 0]
        for a, b, c, d in product(Z, Z, Z, range(1, 6)):
            for k, m in enumerate(switched(j, a, b, c, d)):
                pool.add(tuple(m))
                loss[k] += not tests["success"](P, m)
        totals.append(tuple(loss))
    assert len(pool) == 363 + 39930
    assert totals == [(182, 102), (232, 299), (187, 190)]
    cost = 2*sum(map(sum, totals))
    assert cost == 2384 and 79860 - 33*cost == 1188
    print("Forward and backward losses", totals, "at most", cost, "per colour")
    signatures = set()
    for j, u, v in product(T, range(1, 11), Z):
        signatures.add(frozenset(frozenset(((u*x+v) % 11, (u*y+v) % 11))
                                 for x, y in combinations(Z, 2)
                                 if P[11*j+x] == P[11*j+y]))
    assert len(signatures) == 330
    return pool


def example():
    base = [normal(j, a, (-2*a) % 11) for j, a in product(T, Z)]
    out = base.copy()
    used = set()
    a = 1
    for h in range(15):
        j = 2*h % 3
        b, c = 8*a % 11, 6*a % 11
        m, n = switched(j, a, b, c, 1)
        i, k = m[33], n[33]
        assert i != k and i not in used and k not in used
        used.update((i, k))
        assert all({m[x], n[x]} == {out[i][x], out[k][x]} for x in V)
        out[i], out[k] = m, n
        a = 64*a % 11
    assert set(range(33)) - used == {0, 11, 22}
    for j in T:
        out[11*j] = switched(j, 0, 0, 0, 1)[0]
    assert all(m[33] == i and m != list(base[i]) for i, m in enumerate(out))
    assert not any(regular([x//11 for x in V], 33, m) for m in out)
    tests["proper"](out)
    return out


def regular(t, root, m):
    h = t[m[root]]
    return all((t[x]+t[y]+h) % 3 == 0 for x, y in enumerate(m)
               if x < y and root not in (x, y))


def extend(basis, rows):
    # A row is a pair of bit sets of positions with coefficient 1 or 2.
    # Normalize the leftmost nonzero coordinate, then subtract its pivot.
    new = basis.copy()
    for a in rows:
        b = 0
        while a | b:
            i = (a | b) & -(a | b)
            if i & b:
                a, b = b, a
            if i not in new:
                new[i] = a, b
                break
            x, y = new[i]
            z, w = ~(a | b), ~(x | y)
            a, b = (z & y) | (a & w) | (b & x), (z & x) | (b & w) | (a & y)
    return new


def maximum(M):
    ranks = Counter()
    deficient = set()
    for root in V:
        rows = [[(1 << x) | (1 << y) | (1 << m[root])
                 for x, y in enumerate(m) if x < y and root not in (x, y)]
                for m in M]
        for i, j in combinations(range(33), 2):
            basis = extend({}, rows[i]+rows[j])
            for k in range(j+1, 33):
                r = len(extend(basis, rows[k]))
                ranks[r] += 1
                if r < 32:
                    deficient.add((root, i, j, k))
    assert ranks == {31: 25, 32: 185479}
    # Four regular colours would give four deficient triples at the same root.
    for root, i, j, k in deficient:
        for l in range(k+1, 33):
            assert any((root, x, y, l) not in deficient
                       for x, y in ((i, j), (i, k), (j, k)))
    witness = [int(i) for i in "3200000000220111111110112222222210"]
    assert all(witness.count(i) == 11 for i in T) and witness[0] == 3
    assert [i for i, m in enumerate(M) if regular(witness, 0, m)] == [0, 11, 22]
    print("Ranks over the field of three elements", dict(ranks))

    # Four points supporting three perfect matchings of the factorization.
    colours = tests["proper"](M)
    closed = [s for s in combinations(V, 4)
              if len({colours[e] for e in combinations(s, 2)}) == 3]
    assert closed == [(0, 11, 22, 33)]
    print("Only four-set with three colours", closed[0])


def count_wins(M):
    losses = Counter()
    wins = 0
    for sign, h, u, a, b, c in product((1, -1), T, range(1, 11), Z, Z, Z):
        p = P.copy()
        for j, v in enumerate((a, b, c)):
            for x in Z:
                p[11*(sign*(j+h) % 3)+(u*x+v) % 11] = P[11*j+x]
        failed = [i for i, m in enumerate(M) if not tests["success"](p, m)]
        losses.update(failed)
        wins += not failed
    assert losses == {i: 2384 for i in range(33)}
    assert wins >= 1188
    print("Winning partitions in the example", wins)


if __name__ == "__main__":
    allowed = rates()
    supplied = example()
    assert all(tuple(m) in allowed for m in supplied)
    maximum(supplied)
    count_wins(supplied)
