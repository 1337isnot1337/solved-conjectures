"""Finite parts of the Chung–Erdős–Graham proof. No dependencies or solver."""
from itertools import combinations
from math import comb

# A digit is a point label in hexadecimal, not a mask.
SEEDS = {
    7: "013",
    11: "01235 01269",
    13: "012347 012348 012357 01235b 012367 012378 012379 01237a 01245b 01256b 01257b 012679 012689 0127ab 013578",
    15: "012345e 012347e 012378e 012478c 0125789 01278ae 013789b 015789a 01789ce 0789abe 789abce",
}


def witness(n, k):
    if n < 15:
        factors = {7: (1,), 11: (1, 3, 9, 5, 4), 13: (1, 3, 9)}[n]
        group = [[(a*x + b) % n for x in range(n)] for a in factors for b in range(n)]
    else:
        # Independent actions on two seven-point sets. Fix the last point.
        small = [[(a*x + b) % 7 for x in range(7)] for a in (1, 2, 4) for b in range(7)]
        group = [p + [7+x for x in q] + [14] for p in small for q in small]
    assert all(sorted(p) == list(range(n)) for p in group)
    family = {frozenset(p[int(x, 16)] for x in word)
              for word in SEEDS[n].split() for p in group}
    assert all(len(b) == k for b in family)
    assert not frozenset.intersection(*family)
    assert all(not b.isdisjoint(c) for b, c in combinations(family, 2))
    shadow = {b - {x} for b in family for x in b}
    assert len(shadow) == comb(n, k - 1)
    print(n, "points,", len(family), "blocks,", len(shadow), "covered subsets")


def nine():
    v = range(9)
    blocks = tuple(map(frozenset, combinations(v, 4)))
    triples = tuple(map(frozenset, combinations(v, 3)))
    meet = {e: {f for f in blocks if e & f} for e in blocks}
    through = {t: {f for f in blocks if t <= f} for t in triples}

    def possible(todo, pool):
        if not todo:
            return True
        options = min((through[t] & pool for t in todo), key=len)
        for b in options:
            if possible([t for t in todo if not t <= b], pool & meet[b]):
                return True
        return False

    for a, b in [(1, 1), (1, 2), (1, 3), (2, 2)]:
        g = set(range(1, a+1)) | set(range(4, 4+b)) | set(range(7, 11-a-b))
        fixed = [frozenset(s) for s in ({0, 1, 2, 3}, {0, 4, 5, 6}, g)]
        todo = [t for t in triples if not any(t <= f for f in fixed)]
        pool = set.intersection(*(meet[f] for f in fixed))
        assert not possible(todo, pool)
    print("Nine-point exclusion passed in all four cases")


def table():
    pairs = set()
    for q in range(2, 13):
        for r in range(3, 11):
            for d in range(1, r):
                k = (q - 1) * r + d + 1
                best = (k + 1) * ((k + 2*r - 1) // r)
                for j in range(1, k + 1):
                    best = max(best, j * (k + 1 - j + (j + r - 1) // r))
                if k * (q + 2) >= best:
                    pairs.add((d, r, q))
    rows = [(1, 3, 9), (1, 4, 4), (1, 5, 3), (2, 3, 6), (2, 4, 3)]
    rows.extend((1, r, 2) for r in range(6, 10))
    rows.extend((2, r, 2) for r in range(5, 8))
    rows.extend((3, r, 2) for r in (4, 5))
    assert pairs == {(d, r, q) for d, r, last in rows for q in range(2, last + 1)}
    assert [comb(2*w, w) % (w*w+1) for w in range(4, 11)] == [2, 18, 36, 32, 0, 76, 27]
    print(len(pairs), "competitive triples with q >= 2")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    table()
    for n, k in [(7, 3), (11, 5), (13, 6), (15, 7)]:
        witness(n, k)
    nine()
