"""Exact finite cross-checks for PRIME.md. Run with python3 check_prime.py."""

from collections import Counter, defaultdict
from itertools import permutations
from math import isqrt
from random import Random


def prime(p):
    return p > 1 and all(p % a for a in range(2, isqrt(p) + 1))


def check(rows, Q, L, rng, totals):
    """Tests the path bounds, which do not need the Hall size hypothesis."""
    assert all(Q < p <= 2 * Q and prime(p) for p in rows)
    assert all(R == set(range(min(R), min(R) + p * L, p)) for p, R in rows.items())
    U = set().union(*rows.values())
    m, s = len(U), len(rows)
    assert max(U) - min(U) < Q**2
    A = {x for x in U if rng.randrange(4)}
    k = Counter()
    diag = 0
    for p, R in rows.items():
        for x in R:
            count = sum(y != x and (x - y) % (7 * p) == 0 for y in A & R)
            k[x] += count
            diag += count**2
    D = sum(k.values())
    assert D >= (L // 7 - 1) * sum(len(A & R) for R in rows.values())
    if L >= 28:
        assert D * 14 >= L * sum(len(A & R) for R in rows.values())

    # Enumerate paths before grouping by the first prime and the residue of t.
    paths = []
    steps = defaultdict(dict)
    for p, q in permutations(rows, 2):
        common = rows[p] & rows[q]
        assert len(common) <= 1
        for x in common:
            for z in rows[q] - {x}:
                if (z - x) % (7 * q):
                    continue
                t = (z - x) // 7
                assert [r for r in rows if t % r == 0] == [q]
                assert all(x + j * t in rows[q] for j in range(8))
                part = steps[p, t % p]
                assert t not in part
                part[t] = x
                totals["negative steps"] += int(t < 0)
                for y in rows[p] - {x}:
                    if (y - x) % (7 * p) == 0:
                        paths.append((p, q, x, y, z))
    count_A = sum(y in A and z in A for p, q, x, y, z in paths)
    assert count_A == sum(v * v for v in k.values()) - diag
    assert m * count_A >= D * D - m * L * D
    totals["paths"] += len(paths)
    totals["paths in A"] += count_A
    totals["occupied residue classes"] += len(steps)

    M = {}
    second = 0
    for p, R in rows.items():
        hist = Counter(x % p for x in U)
        second += sum(v * v for v in hist.values())
        for c in range(p):
            M[p, c] = max(hist[(min(R) + j * c) % p] for j in (1, 4, 5, 7))
    assert second <= s * m + m * (m - 1)
    assert sum(v * v for v in M.values()) <= 4 * second
    for (p, c), part in steps.items():
        pairs = [(x + t, x + 7 * t) for t, x in part.items()]
        assert len({u - v for u, v in pairs}) == len(part)
        projected = max(len({a * u + b * v for u, v in pairs})
                        for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)))
        assert len(part)**4 <= projected**7 <= M[p, c]**7
        totals["classes with multiple steps"] += int(len(part) > 1)

    for mode in range(4):
        forms, lists = {}, {}
        if mode == 0:
            sums = {y + z for y in A for z in A}
        for p in rows:
            if mode == 0:
                forms[p] = (1, 1, 0, 0)
                lists[p] = sums
            else:
                forms[p] = (p if mode == 1 else -3, 2 - p, rng.randrange(-8, 9), p)
                lists[p] = set()
        outputs = []
        for p, q, x, y, z in paths:
            a, d, e, f = forms[p]
            w = a * y + d * z + e * x + f
            outputs.append((p, w))
            if mode == 1 or (mode == 2 and rng.randrange(3) == 0):
                lists[p].add(w)
        W = sum(w in lists[p] for p, w in outputs)
        if mode == 0:
            assert W >= count_A
        elif mode == 1:
            assert W == len(paths)
        elif mode == 3:
            assert W == 0
        h = {}
        for p, R in rows.items():
            a, d, e, f = forms[p]
            hist = Counter(w % p for w in lists[p])
            residues = [((a + d + e) * min(R) + 7 * d * c + f) % p for c in range(p)]
            assert len(set(residues)) == p
            for c, r in enumerate(residues):
                h[p, c] = min(L, hist[r])
        grouped = 0
        for (p, c), part in steps.items():
            a, d, e, f = forms[p]
            for t, x in part.items():
                values = {a * y + d * (x + 7 * t) + e * x + f for y in rows[p]
                          if y != x and (x - y) % (7 * p) == 0}
                hits = values & lists[p]
                assert len(hits) <= h[p, c]
                grouped += len(hits)
        assert W == grouped
        upper = sum(h[key] * len(part) for key, part in steps.items())
        weighted = sum(h[key] * v**2 for key, v in M.items())
        assert W <= upper
        assert upper**8 <= sum(h.values()) * weighted**7
        assert sum(h.values()) <= sum(map(len, lists.values()))
        assert weighted <= 4 * L * (s * m + m * m)
        totals["list tests"] += 1
    totals["families"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the integer assertions.")
    r = Random(711)
    results = Counter()
    Q = 67
    primes = [p for p in range(Q + 1, 2 * Q + 1) if prime(p)]
    for length in (8, 15, 28, 32):
        for i in range(20):
            origin = r.randint(-1000, 1000)
            if i < 2:
                # Common first or last point. For 71 the steps 4*73 and 79 coincide mod 71.
                rows = {p: {origin + (-1)**i * j * p for j in range(length)} for p in primes}
            elif i < 12:
                offset = r.randrange(length)
                rows = {p: {origin + (j - offset) * p for j in range(length)} for p in primes}
            else:
                rows = {}
                for p in primes:
                    b = origin + r.randrange(p)
                    rows[p] = {b + j * p for j in range(length)}
            check(rows, Q, length, r, results)
    assert results["classes with multiple steps"] > 0 and results["negative steps"] > 0
    for name, count in sorted(results.items()):
        print(name, count)
