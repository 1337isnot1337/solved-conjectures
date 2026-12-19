"""Covering certificate and exhaustive tests for the hull argument in LOWER.md.

Run with Python 3.10+ without -O. Only standard-library modules are used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def examples():
    # Every ordering of six well-separated ordinates.
    yield from permutations(7**k for k in range(6))
    rng = Random(838)
    for _ in range(40):
        yield tuple(rng.sample(range(10_000), 9))


def check(y):
    n = len(y)
    points = tuple(range(n))
    slope = {(i, j): Fraction(y[j] - y[i], j - i)
             for i, j in combinations(points, 2)}
    assert all(slope[i, j] != slope[j, k]
               for i, j, k in combinations(points, 3))
    subsets = [a for k in range(1, n + 1)
               for a in combinations(points, k)]
    joins = fibres = 0
    for sign in (-1, 1):  # upper hull, then lower hull
        # In these coordinates both kinds of chain have increasing slopes.
        value = {ij: sign * v for ij, v in slope.items()}

        def hull(a):
            stack = []
            for j in a:
                while len(stack) > 1 and (
                    value[stack[-2], stack[-1]] > value[stack[-1], j]
                ):
                    stack.pop()
                stack.append(j)
            return tuple(stack)

        chains = [a for a in subsets if hull(a) == a]
        last = {p: [value[a[-2:]] for a in chains
                    if len(a) > 1 and a[-1] == p] for p in points}

        def count_at(p, t):
            return 1 + sum(v <= t for v in last[p])

        # Compare the incremental computation against direct enumeration.
        for q in points:
            total = 1
            bad = 0
            for p in sorted(range(q), key=lambda p: value[p, q]):
                t = value[p, q]
                added = count_at(p, t)
                total += added
                assert total == count_at(q, t)
                bad += total < 2 * added
            assert total == 1 + len(last[q])
            assert 2**bad <= total

        # Test every one-chain fibre, without a path-code restriction.
        for cut in range(1, n):
            left = [a for a in chains if a[-1] < cut]
            right = [b for b in chains if b[0] >= cut]
            counts = Counter(hull(a + b) for a, b in product(left, right))
            joins += sum(counts.values())
            fibres += len(counts)
            for chain, size in counts.items():
                e, f = next((i, j) for i, j in zip(chain, chain[1:])
                            if i < cut <= j)
                t = value[e, f]
                assert size * count_at(e, t) <= len(chains) * count_at(f, t)
    return joins, fibres


# Mass per word, indexed up to reversal and bitwise complement.
# Total weight of all orbits, with multiplicity, is one million.
MASSES = {
    "00000000": 61797, "00000011": 51804, "00000101": 4998,
    "00000110": 9046, "00001010": 6503, "00001100": 37976,
    "00001111": 49493, "00010001": 164, "00010100": 6178,
    "00010111": 8001, "00011000": 13953, "00011101": 1840,
    "00011110": 3694, "00100001": 1024, "00101011": 9543,
    "00110011": 37643, "00110101": 2552, "00111001": 3848,
    "00111010": 5507, "00111100": 43870, "01010101": 4323,
    "01111110": 1109,
}


def centres():
    weights = {}
    for key, weight in MASSES.items():
        rev = key[::-1]
        flip = key.translate(str.maketrans("01", "10"))
        orbit = {key, rev, flip, flip[::-1]}
        assert key == min(orbit)
        for z in orbit:
            h = tuple(map(int, z))
            assert len(h) == 8 and sum(h) % 2 == 0
            assert h not in weights and weight > 0
            weights[h] = weight
    assert sum(weights.values()) == 10**6
    return weights


def hits(b, h, s):
    for x, y in zip(b, h):
        s += x - y
        if s not in (0, 1):
            return False
    return True


def matrix(weights):
    coeff = {}
    for b in product((0, 1), repeat=8):
        a, c = (sum(w for h, w in weights.items() if hits(b, h, s))
                for s in (0, 1))
        assert a > 0 and c > 0
        coeff[b] = Fraction(10**12, 16**2 * a * c)**4
    assert len(coeff) == 256
    return coeff


def apply(coeff, v):
    return {x: sum(coeff[x + (a,)] * v[x[1:] + (a,)]
                   for a in (0, 1))
            for x in v}


def check_cover():
    weights = centres()
    coeff = matrix(weights)
    v = dict.fromkeys(product((0, 1), repeat=7), 1)
    for _ in range(80):
        u = apply(coeff, v)
        # The rounding only constructs a candidate positive vector.
        v = {x: 1 + (10**8 * y) // u[(0,) * 7] for x, y in u.items()}
    assert len(v) == 128 and min(v.values()) > 0
    u = apply(coeff, v)
    ratio = max(u[x] / v[x] for x in v)
    print(f"{len(weights)} centres, {len(coeff)} blocks, {len(v)} states")
    assert ratio < Fraction(1603, 1000)
    assert 1603**1000 < 1000**1000 * 2**681
    lam = Fraction(1, 64)
    c = (1 + lam)**2 / (4 * (2 + lam)
                       * (Fraction(1, 2) + lam * Fraction(681, 1000)))
    assert c == Fraction(1056250, 4215849)
    print(f"ratio < 1603/1000, certified coefficient {c}")
    assert c > Fraction(501, 2000)


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    check_cover()
    total = Counter()
    for y in examples():
        joins, fibres = check(y)
        total.update(configurations=1, joins=joins, fibres=fibres)
    print(dict(total))


if __name__ == "__main__":
    main()
