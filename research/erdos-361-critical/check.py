"""Finite cross-checks for the integer-cutoff theorem. Standard library only."""

from math import comb, gcd, isqrt, lcm


def triangular(n):
    return n * (n + 1) // 2


def interval_surplus(k, z):
    if z <= k:
        return k - 1 + (z - 1) // k
    return (isqrt(1 + 8 * (z + comb(k, 2) - 1)) - 1) // 2


def check_surplus():
    cases = 0
    for k in range(2, 17):
        for z in range(-k * k, k * k + 1):
            # Minimize h for each e independently using (1).
            best = max(e - max(0, (triangular(e) - comb(k, 2) - z) // k + 1)
                       for e in range(4 * k + 1))
            assert interval_surplus(k, z) == best
            cases += 1
    return cases


def check_distinct_sums():
    cases = 0
    for v in range(2, 13):
        for mask in range(1 << v):
            points = [x for x in range(1, v + 1) if mask >> (x - 1) & 1]
            m = len(points)
            sums = [1] + [0] * m
            for i, x in enumerate(points):
                for j in range(i + 1, 0, -1):
                    sums[j] |= sums[j - 1] << x
            for j in range(2, m + 1):
                lo = j * (v - m) + triangular(j)
                hi = v + sum(points[:j - 1])
                for s in range(lo, hi + 1):
                    assert sums[j] >> s & 1, (v, points, j, s)
                    cases += 1
    return cases


def check_constructions():
    cases = 0
    for k in range(2, 10):
        r = k + 1
        t = lcm(*range(1, r)) * 36
        for n in (t // k - 1, t // k):
            base = (t - comb(r, 2)) // r
            e = k - 2 + (t != n * k)
            assert triangular(e) + k * n - comb(k, 2) < t
            assert r * base + triangular(r) > t
            assert n - base + e >= n // r + r - 2
            cases += 1
    # Direct progression cutoff tests on both sides of the critical ratio.
    for d in range(3, 12):
        n = 1200
        for t in range((d - 2) * n - 60, (d - 1) * n + 61, 7):
            if gcd(t, d) != 1:
                continue
            terms = list(range(-t % d, n + 1, d))
            # Compare exact integer inequalities to the explicit suffix scan.
            size = max(d - 2, sum(2 * (d - 1) * x + d * (d - 1) * (d - 2) > 2 * t
                                  for x in terms))
            pos = 0
            while pos + d - 1 <= len(terms) and sum(terms[pos:pos + d - 1]) <= t:
                pos += 1
            assert size == len(terms) - pos
            cases += 1
    return cases


def inevitable(n):
    """Bit t of row s means that every s-set in [1,n] hits t."""
    rows = [-1] * (n + 1)

    def visit(x, size, sums):
        rows[size] &= sums
        for y in range(x, n + 1):
            visit(y + 1, size + 1, sums | (sums << y))

    visit(1, 0, 1)
    return rows


def small_examples():
    for n in range(8, 20):
        rows = inevitable(n)
        for k in (2, 3, 4, 5):
            for b in (0, 1):
                t = k * (n + b)
                if t % lcm(*range(1, k + 1)):
                    continue
                actual = max(s for s, bits in enumerate(rows) if not bits >> t & 1)
                eventual = n - (t - comb(k + 1, 2)) // (k + 1) + k - 2 + b
                yield n, t, actual, eventual


def check_inverse_range():
    """Compare the predicted obstruction with all cyclic two-class choices."""
    def prime(n):
        return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

    cases = 0
    for q in range(8, 129):
        base = lcm(*range(1, q))
        if base % q == 0:
            continue
        for s in (base, base * (q + 1), base * (q + 2), base * (q + 3)):
            if s % q == 0:
                continue
            p = q
            while not prime(p) or s % p == 0:
                p += 1
            predicted = max((q - 1) ** 2, (p - 1) * (2 * q - p))
            # Work in units of 1/q. The target residues run through the
            # multiples of gcd(s,d) as T varies, with the extra class 1.
            best = (q - 1) ** 2
            for d in range(q, 2 * q):
                for j in range(gcd(s, d), d, gcd(s, d)):
                    best = max(best, j * (2 * q - d))
            assert best == predicted, (q, s, p, best, predicted)
            cases += 1
    return cases


def check_three_classes():
    """Exhaust the possible small-doubling triples at the two critical orders."""
    triples = 0
    for q in range(8, 51):
        for d in (2 * q - 2, 2 * q - 1):
            for u in range(1, d):
                for v in range(u + 1, d):
                    if gcd(u, v, d) > 1:
                        continue
                    if len({0, u, v, (2 * u) % d, (u + v) % d, (2 * v) % d}) == 6:
                        continue
                    reached = {0}
                    for _ in range(q - 2):
                        reached = {(x + y) % d for x in reached for y in (0, u, v)}
                    step = gcd(lcm(*range(1, q)), d)
                    targets = set(range(step, d, step)) - reached
                    missing = targets - {(x + y) % d for x in reached for y in (0, u, v)}
                    assert not missing, (q, d, u, v, missing)
                    if d % 2 == 0 and targets:
                        assert (2 * u) % d not in (0, u, v)
                        assert (2 * v) % d not in (0, u, v)
                    triples += 1
    return triples


if __name__ == "__main__":
    print("Inverse range cases:", check_inverse_range())
    print("Three-class supports:", check_three_classes())
    print("Surplus comparisons:", check_surplus())
    print("Restricted sums checked:", check_distinct_sums())
    print("Construction checks:", check_constructions())
    examples = list(small_examples())
    misses = [row for row in examples if row[2] != row[3]]
    assert len(examples) == 46 and len(misses) == 31
    assert all(actual > bound for _, _, actual, bound in misses)
    print("Exact finite comparisons:", len(examples))
    print("Differences (N, t, actual, eventual):", misses)
