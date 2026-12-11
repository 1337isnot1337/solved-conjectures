"""Check the small witnesses, parameter table and positive-hint LRAT refutations.

Run with Python 3.12+ and no third-party packages. Supply n and k to print DIMACS.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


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


def witness(n, k):
    period = 7 if n == 15 else n
    reps = [0b1011] if n == 7 else [
        int(h, 16) for size, h in map(str.split, (HERE / "orbits.txt").read_text().splitlines())
        if int(size) == n
    ]
    family = set()
    for word in reps:
        assert 0 < word < 1 << n and word.bit_count() == k
        for shift in range(period):
            family.add(sum(1 << ((i+shift) % period if i < period else i)
                           for i in range(n) if word & (1 << i)))
    common = (1 << n) - 1
    shadow = set()
    for b in family:
        common &= b
        shadow.update(b ^ (1 << i) for i in range(n) if b & (1 << i))
    assert common == 0
    assert all(x & y for x, y in combinations(family, 2))
    assert len(shadow) == comb(n, k - 1)
    print(n, "points,", len(family), "intersecting blocks covering", len(shadow), "subsets")


def clauses(n, k):
    vertices = frozenset(range(n))
    number = {frozenset(e): i for i, e in enumerate(combinations(range(n), k), 1)}
    B = frozenset(range(k))
    A = frozenset(range(k, 2*k))
    S = vertices - A - B
    s = len(S)
    # The normal form in finite.md. Labels in A start at k.
    yield [number[B]]
    for j in range(s + 2):
        yield [number[(A - {k+j}) | {j}]]
        for a in range(j):
            yield [-number[(A - {k+j}) | {a}]]
    yield [number[(B - set(range(s+1))) | S | {k+s+1}]]
    if s == 2:
        yield [number[(B - {0, 1, c}) | S | {k+2}] for c in (3, 4)]
    for e, i in number.items():
        for f in combinations(sorted(vertices-e), k):
            j = number[frozenset(f)]
            if i < j:
                yield [-i, -j]
    for f in combinations(range(n), k-1):
        F = frozenset(f)
        yield [number[F | {j}] for j in sorted(vertices-F)]


def refute(n, k):
    # Each line is a new clause, 0, then earlier clause numbers, 0.
    db = [None, *clauses(n, k)]
    first = len(db)
    with (HERE / "certificates" / f"{n}.lrat").open() as trace:
        for line in trace:
            index, *rest = map(int, line.split())
            sep = rest.index(0)
            clause, hints = rest[:sep], rest[sep+1:-1]
            assert index == len(db) and rest[-1] == 0 and hints
            # Assume the new clause false. Follow the indicated unit propagations.
            false = set(clause)
            for i, h in enumerate(hints):
                assert 0 < h < index
                remaining = [lit for lit in db[h] if lit not in false]
                if i + 1 == len(hints):
                    assert not remaining
                else:
                    assert len(remaining) == 1
                    false.add(-remaining[0])
            db.append(clause)
    assert len(db) > first and db[-1] == []
    print(n, "points,", first-1, "input clauses,", len(db)-first, "checked deductions to contradiction")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if len(sys.argv) == 3:
        n, k = map(int, sys.argv[1:])
        cnf = list(clauses(n, k))
        print("p cnf", comb(n, k), len(cnf))
        for clause in cnf:
            print(*clause, 0)
    else:
        table()
        for n, k in [(7, 3), (11, 5), (13, 6), (15, 7)]:
            witness(n, k)
        for n, k in [(9, 4), (12, 5), (14, 6), (17, 7)]:
            refute(n, k)
