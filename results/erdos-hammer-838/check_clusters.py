"""Finite tests for the two local arguments in CLUSTERS.md.

Run with standard Python 3.10+ without -O. All comparisons are exact.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def subsets(seq):
    for k in range(len(seq) + 1):
        yield from combinations(seq, k)


def slopes(y):
    points = tuple(range(len(y)))
    m = {(i, j): Fraction(y[j] - y[i], j - i)
         for i, j in combinations(points, 2)}
    assert all(m[i, j] != m[j, k] for i, j, k in combinations(points, 3))
    return m


def chain(m, q, sign):
    return all((m[j, k] - m[i, j]) * sign > 0
               for i, j, k in zip(q, q[1:], q[2:]))


def sweep(m, n, sign):
    """At each gap, encode the two lengths using a monotone word."""
    paths = [[()] for _ in range(n)]
    left, right = [0] * n, [0] * n
    for i, j in sorted(m, key=lambda e: m[e] * sign):
        a = max(left[j], left[i] + 1)
        b = max(right[i], right[j] + 1)
        paths[j].append(paths[j][-1] + (0,) * (a - left[j]))
        paths[i].append(paths[i][-1] + (1,) * (b - right[i]))
        left[j], right[i] = a, b
    return paths


def arm_chains(m, points, p, sign):
    """Independently enumerate the chains and their slopes at p."""
    result = []
    for side in (-1, 1):
        options = []
        for q in subsets([i for i in points if (i - p) * side > 0]):
            if not q:
                continue
            z = q + (p,) if side < 0 else (p,) + q
            if chain(m, z, sign):
                slope = m[z[-2:]] if side < 0 else m[z[:2]]
                options.append((len(q), slope))
        result.append(options)
    return result


def check_codes(y):
    m = slopes(y)
    n = len(y)
    f, g = (sweep(m, n, sign) for sign in (1, -1))
    codes = []
    for p in range(n):
        a, b = arm_chains(m, range(n), p, 1)
        c, d = arm_chains(m, range(n), p, -1)
        incident = sorted(m[edge] for edge in m if p in edge)
        gaps = [incident[0] - 1, *[(lo + hi) / 2
                                   for lo, hi in zip(incident, incident[1:])],
                incident[-1] + 1]
        codes.append([])
        for j, theta in enumerate(gaps):
            low, high = f[p][j], g[p][n - 1 - j]
            for word, arms, sign in ((low, (a, d), 1), (high, (c, b), -1)):
                for bit, options in enumerate(arms):
                    rank = max((r for r, s in options if (theta - s) * sign > 0),
                               default=0)
                    assert word.count(bit) == rank
            codes[-1].append((low, high))
    checks = 0
    for first, second in combinations(codes, 2):
        for (a, b), (c, d) in product(first, second):
            k = min(len(b), len(d))
            assert a != c or b[:k] != d[:k]
            checks += 1
    return checks


def check_brackets(y, inner):
    """All admissible left/right arms and all internal chains.

    The exterior vertices must be on the proper side of every internal
    secant. The left arm need only turn correctly at its last exterior
    point for the leftmost allowed insertion, likewise on the right.
    """
    m = slopes(y)
    outer = tuple(i for i in range(len(y)) if i not in inner)
    if inner == (3, 4, 5, 6):
        for edge in ((0, 2), (7, 9)):
            i, j = edge
            above = {y[p] > y[i] + (p - i) * m[edge] for p in inner}
            assert len(above) == 2
    total = 0
    for sign in (1, -1):
        def good(v):
            return all((y[v] - y[i] - (v - i) * m[i, j]) * sign > 0
                       for i, j in combinations(inner, 2))

        candidates = [i for i in outer if good(i)]
        for a in inner:
            for b in inner:
                if a > b:
                    continue
                left = subsets([i for i in candidates if i < a])
                right = subsets([i for i in candidates if i > b])
                prefixes = [q for q in left if chain(m, q + (a,), sign)]
                suffixes = [q for q in right if chain(m, (b,) + q, sign)]
                for z in subsets([i for i in inner if a <= i <= b]):
                    if z and chain(m, z, sign):
                        for lft, rgt in product(prefixes, suffixes):
                            assert chain(m, lft + z + rgt, sign)
                            total += 1
    return total


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    checks = sum(check_codes(y) for y in permutations(7**i for i in range(6)))
    # An exact 2**H bound would be false, even for H = 2.
    y = (0, 2, 5, 5, 2, 0)
    m = slopes(y)
    assert all(abs(s) < 4 for s in m.values())
    for word in sweep(m, 6, -1)[:3] + sweep(m, 6, 1)[3:]:
        assert len(word[-1]) == 2
    # Some triples with one inner and two exterior points can change
    # orientation as the point of insertion moves.
    joins = interleaved = 0
    for group in permutations((0, 1, 7, 49)):
        for signs in product((-1, 1), repeat=2):
            left = tuple(signs[0] * v for v in (2017, 811, 1150))
            right = tuple(signs[1] * v for v in (1153, 965, 2137))
            joins += check_brackets(left + group + right, (3, 4, 5, 6))
            u, v, w, z = group
            p, q, r = left
            a, b, c = right
            interleaved += check_brackets(
                (p, u, q, v, r, a, w, b, z, c), (1, 3, 6, 8))
    print(f"{checks:,} marked pairs, {joins:,} separated and "
          f"{interleaved:,} interleaved substitutions, "
          "six-point obstruction checked")


if __name__ == "__main__":
    main()
