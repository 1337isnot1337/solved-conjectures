"""Exact finite checks of the signed length period argument.

Python 3.10+, standard library, assertions enabled. All tests use integers
or rational numbers. The program never constructs the general bound (6).
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd, prod
from random import Random


def valuation(a, p):
    assert a
    e = 0
    while a % p == 0:
        e += 1
        a //= p
    return e


@cache
def determinant(rows):
    if not rows:
        return 1
    return sum((-1) ** i * x *
               determinant(tuple(r[:i] + r[i+1:] for r in rows[1:]))
               for i, x in enumerate(rows[0]) if x)


def exponent(p, rows, heights):
    """Formula (9) using all nonempty minors and the empty one."""
    if not rows:
        return 0
    best = 0
    for k in range(1, min(len(rows), len(rows[0])) + 1):
        for sel in combinations(range(len(rows)), k):
            total = sum(heights[i] for i in sel)
            for cols in combinations(range(len(rows[0])), k):
                x = determinant(tuple(tuple(rows[i][j] for j in cols) for i in sel))
                if x:
                    best = max(best, total - valuation(x, p))
    return best


def check_matrix():
    rng = Random(872)
    count = 0
    consistent = 0
    for p, M in [(2, 4), (3, 2), (5, 2), (7, 1)]:
        for d, n in product(range(1, 4), range(1, 6)):
            for _ in range(10):
                rows = [tuple(rng.randrange(-7, 8) for _ in range(d)) for i in range(n)]
                rhs = [rng.randrange(-6, 7) for i in range(n)]
                heights = [rng.randrange(M + 1) for i in range(n)]
                u = exponent(p, rows, heights)
                v = exponent(p, [r + (b,) for r, b in zip(rows, rhs)], heights)
                assert u <= v
                predicted = p ** (M * d - u) if u == v else 0
                tests = [(r, b, p ** h) for r, b, h in zip(rows, rhs, heights)]
                actual = sum(all((sum(a * z for a, z in zip(r, x)) - b) % q == 0
                                 for r, b, q in tests)
                             for x in product(range(p ** M), repeat=d))
                assert actual == predicted
                count += 1
                consistent += bool(actual)
    return count, consistent


def local_bits(residues, moduli, m):
    return [sum(1 << j for j, (r, q) in enumerate(zip(residues, moduli))
                if x % q == r) for x in range(m)]


def check_intersections():
    """Compare all positive membership intersections with direct counting."""
    rng = Random(54)
    total = feasible = 0
    for p, M in [(2, 3), (3, 2), (5, 1)]:
        m = p ** M
        for a in [(2, 3, -5), (6, 10, -15), (4, -9), (-3, 1)]:
            assert gcd(*a) == 1
            t = len(a)
            for _ in range(7):
                b = rng.randrange(-6, 7)
                k = (0, M, rng.randrange(M + 1))
                moduli = [p ** h for h in k]
                r = [rng.randrange(q) for q in moduli]
                bits = local_bits(r, moduli, m)
                counts = Counter(tuple(bits[x] for x in xs)
                                 for xs in product(range(m), repeat=t)
                                 if (sum(c*x for c, x in zip(a, xs)) - b) % m == 0)
                assert sum(counts.values()) == m ** (t-1)
                for needs in product(range(8), repeat=t):
                    actual = sum(count for mask, count in counts.items()
                                 if all(v & w == w for v, w in zip(mask, needs)))
                    chosen = []
                    consistent = True
                    for w in needs:
                        labels = [j for j in range(3) if w >> j & 1] + [0]
                        i = max(labels, key=lambda j: k[j])
                        consistent &= all(r[i] % moduli[j] == r[j] for j in labels)
                        chosen.append(i)
                    d = min(k[i] + valuation(c, p) for i, c in zip(chosen, a))
                    consistent &= (sum(c * r[i] for i, c in zip(chosen, a)) - b) % p**d == 0
                    expected = p ** (M * (t-1) - sum(k[i] for i in chosen) + d) if consistent else 0
                    assert expected == actual
                    total += 1
                    feasible += bool(actual)
    return total, feasible


def profiles(p, k, a, b):
    """Enumerate exact local lists across all choices of label residues."""
    m = p ** max(k)
    assert a[0] == 1
    tuples = [((b - sum(c * x for c, x in zip(a[1:], xs))) % m,) + xs
              for xs in product(range(m), repeat=len(a)-1)]
    moduli = [p ** h for h in k]
    result = set()
    for residues in product(*(range(q) for q in moduli)):
        bits = local_bits(residues, moduli, m)
        if len(a) == 2:
            solving = frozenset((bits[x], bits[y]) for x, y in tuples)
        else:
            solving = frozenset((bits[x], bits[y], bits[z]) for x, y, z in tuples)
        result.add((frozenset(bits), solving))
    return result, prod(moduli), prod(moduli) * len(tuples)


def check_profiles():
    comparisons = residues = tuples = 0
    # Each prime exceeds the number of tests in either application
    # of the avoidance argument. Two residue labels suffice here.
    for a, b, configs in [
        ((1, -2), 1, [(19, (1, 2)), (23, (1, 2))]),
        ((1, 2), -2, [(19, (1, 1)), (23, (1, 1))]),
        ((1, 2), -1, [(19, (0, 1)), (19, (0, 2)), (23, (0, 2))]),
        ((1, 1, -2), 1, [(41, (1, 1)), (43, (1, 1))]),
        ((1, 2, 3), 0, [(41, (1, 1)), (43, (1, 1))]),
    ]:
        expected = None
        for p, k in configs:
            assert p > 4 + 3**len(a) + 2 * len(a)
            lists, r, s = profiles(p, k, a, b)
            if expected is None:
                expected = lists
            else:
                assert expected == lists
                comparisons += 1
            residues += r
            tuples += s
    return comparisons, residues, tuples


def check_signed_tails():
    """Exercise both deletion and the signed density calculation."""
    total = mixed = 0
    for p, smaller in [(2, 1), (3, 2), (5, 3)]:
        for exps in product(range(4), repeat=4):
            heights = sorted(set(exps) | {0})
            for signs in product([-1, 1], repeat=4):
                amounts = [Fraction(sign, q * p**k)
                           for sign, q, k in zip(signs, [1, 7, 11, 13], exps)]
                tails = [sum(u for u, k in zip(amounts, exps) if k >= h)
                         for h in heights[1:]]
                if any(z < 0 for z in tails):
                    continue
                for new in {1, smaller}:
                    w = Fraction(p, new)
                    gain = sum(u * (w**k - 1) for u, k in zip(amounts, exps))
                    telescoped = sum((w**y - w**x) * z
                                     for x, y, z in zip(heights, heights[1:], tails))
                    assert gain == telescoped and gain >= 0
                    total += 1
                    mixed += min(signs) < max(signs)
    return total, mixed


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print("Affine systems and consistent systems:", check_matrix())
    print("Intersections and positive intersections:", check_intersections())
    print("Profile comparisons, residue choices and solving tuples:", check_profiles())
    print("Tail identities and mixed-sign cases:", check_signed_tails())
