"""Finite checks for common.md. Run with Python 3.12 or newer."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_trees import relations


def check_tuple(ns, cutoff, counts):
    positions = set(range(len(ns)))
    g = gcd(*ns)
    reduced = [n // g for n in ns]
    b = reduced.copy()
    factors = defaultdict(lambda: 1)
    for p in range(cutoff + 1, max(reduced) + 1):
        if any(p % j == 0 for j in range(2, p)):
            continue
        if any(u % (p*p) == 0 for u in reduced):
            counts["repeated prime"] += 1
            return
        mark = frozenset(i for i, u in enumerate(reduced) if u % p == 0)
        if mark:
            assert 2 <= len(mark) < len(ns)
            factors[mark] *= p
            for i in mark:
                b[i] //= p
    mid = [s for s in factors if len(s) <= len(ns)-2]
    crossing = any(a & d and a-d and d-a and positions-a-d
                   for a, d in combinations(mid, 2))
    eligible = positions.intersection(*mid)
    if not eligible:
        counts["no common position"] += 1
        return
    counts["crossing" if crossing else "compatible"] += 1
    for h in eligible:
        I = frozenset(positions-{h})
        u = factors.get(I, 1)
        x = {I-s: v for s, v in factors.items() if h in s}
        assert all(0 < len(t) < len(I) for t in x)
        assert ns[h] == g * b[h] * prod(x.values())
        c = [lcm(*b) // a for a in b]
        signs = [-1] + [1] * (len(ns)-1)
        y = {}
        for i in I:
            assert ns[i] == g * b[i] * u * prod(v for t, v in x.items() if i not in t)
            y[i] = c[i] * prod(v for t, v in x.items() if i in t)
            assert y[i] == lcm(*ns) // ns[i]
        assert c[h] * u == abs(sum(signs[i] * y[i] for i in I))
        for t, v in x.items():
            a = sum(signs[i] * (y[i] // v) for i in t)
            b0 = sum(signs[i] * y[i] for i in I-t)
            assert a * b0 and abs(a*v + b0) == c[h] * u
        counts["position checks"] += 1


def span_basis(rows):
    """Return an exact echelon basis, without reduction above pivots."""
    basis = {}
    for row in rows:
        r = list(map(Fraction, row))
        for j in range(len(r)):
            x = r[j]
            if not x:
                continue
            if j not in basis:
                basis[j] = [v/x for v in r]
                break
            r = [a - x*b for a, b in zip(r, basis[j])]
    return basis


def rank_checks():
    total = 0
    for k in (2, 3, 4):
        cube = list(range(1, (1 << k)-1))
        rows = [[((t >> i) & 1) - (t >> (k-1)) for i in range(k-1)] for t in cube]
        for bits in range(1, 1 << len(cube)):
            vectors = [r for i, r in enumerate(rows) if (bits >> i) & 1]
            d = len(span_basis(vectors))
            assert bits.bit_count() + 1 <= (1 << (d+1))-1
            if d == 1:
                ts = [t for i, t in enumerate(cube) if (bits >> i) & 1]
                assert len(ts) == 1 or (len(ts) == 2 and sum(ts) == (1 << k)-1)
            if any((bits >> i) & (bits >> (len(cube)-1-i)) & 1
                   for i in range(len(cube))):
                assert len(span_basis([[1]+r for r in vectors])) == d+1
            total += 1
    return total


def lower_exp(x):
    return sum(x**i / factorial(i) for i in range(14))


if __name__ == "__main__":
    assert __debug__
    counts = Counter()
    for ns in relations(48):
        for cutoff in (1, 3, 7):
            check_tuple(ns, cutoff, counts)
    assert counts["crossing"] and counts["compatible"]
    print(dict(counts))
    print("nonempty incidence families", rank_checks())
    assert lower_exp(Fraction(39, 20)) > 7
    assert 3/lower_exp(Fraction(1)) + 1/lower_exp(Fraction(3, 2)) < Fraction(14, 10)
    print("strict log margins verified")
