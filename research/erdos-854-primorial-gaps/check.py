#!/usr/bin/env python3
"""Finite checks of the endpoint and signed-sieve arguments. Run with python3 check.py."""

from collections import Counter
from itertools import combinations, pairwise
from math import gcd, prod


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, p))]


def crt(classes):
    value, modulus = 0, 1
    for p, c in classes.items():
        value += modulus * ((-c - value) * pow(modulus, -1, p) % p)
        modulus *= p
    return value, modulus


def repair(classes, new, x, y, budget):
    kept = {p: c for p, c in classes.items() if x % p != c and y % p != c}
    holes = [i for i in range(x + 1, y)
             if all(i % p != c for p, c in kept.items())]
    assert len(holes) <= budget
    # Distinct new primes, even when one new class fills several old holes.
    for v in holes:
        q = next(p for p in new if p not in kept and (v - x) * (y - v) % p)
        kept[q] = v % q
    for q in classes.keys() | set(new):
        if q not in kept:
            kept[q] = next(i for i in range(q) if i not in (x % q, y % q))
    b, modulus = crt(kept)
    assert modulus == prod(classes) * prod(new)
    assert gcd(b + x, modulus) == gcd(b + y, modulus) == 1
    assert all(gcd(b + v, modulus) > 1 for v in range(x + 1, y))
    if y - x > 2:
        assert (b + x) % modulus < (b + y) % modulus
    return len(holes)


def exercise(left, right, old, tail, z, stats):
    n = right - left - 1
    classes = {p: -left % p for p in old}
    hits = {i: [p for p, c in classes.items() if i % p == c]
            for i in range(1, n + 1)}
    assert all(hits.values())
    s = {i: qs for i, qs in hits.items() if qs[0] >= z}
    if not s:
        return
    h = max(Counter(p for qs in s.values() for p in qs).values())
    for choose in (min, max):
        counts = Counter(choose(qs) for qs in s.values())
        load = {i: sum(counts[p] for p in qs) for i, qs in s.items()}
        assert sum(load.values()) <= h * len(s)
        assert 2 * sum(v <= 2 * h for v in load.values()) >= len(s)
        for x, y in combinations(s, 2):
            cost = load[x] + load[y]
            new = tail[:cost + 2 * n.bit_length() + 1]
            assert len(new) == cost + 2 * n.bit_length() + 1
            holes = repair(classes, new, x, y, cost)
            stats["pairs"] += 1
            stats["with_holes"] += bool(holes)
            stats["overlap"] += max(len(s[x]), len(s[y])) > 1


def sieve_checks(ps):
    """Check the signed minorant and its rational-frequency means by exact CRT counts."""
    counts = Counter()
    for size in range(3, 9):
        base = ps[:size]
        period = prod(base)
        masks = range(1 << size)
        factors = [[p for i, p in enumerate(base) if m >> i & 1] for m in masks]
        moduli = list(map(prod, factors))
        multiplicities = [prod(p - 1 for p in base if p not in f) for f in factors]
        assert sum(multiplicities) == period
        cutoffs = {base[-1] ** 2 + 1}
        # Place the level on and just past strict cubic inequalities.
        for f in factors:
            if f and len(f) % 2 == 0:
                u = prod(f) * min(f) ** 2
                if u > base[-1] ** 2:
                    cutoffs.update((u, u + 1))
        for level in sorted(cutoffs):
            retained = {}
            for m, f in enumerate(factors):
                if all(prod(f[-j:]) * f[-j] ** 2 < level
                       for j in range(2, len(f) + 1, 2)):
                    assert moduli[m] < level
                    retained[m] = (-1) ** len(f)
            values = [sum(sign for m, sign in retained.items() if (m & hit) == m)
                      for hit in masks]
            assert values[0] == 1 and max(values[1:]) <= 0
            counts["hit_patterns"] += len(values)
            counts["negative"] += sum(v < 0 for v in values)
            # At each prime the Ramanujan sum equals p-1 on a hit and -1 otherwise.
            sums = [v * w for v, w in zip(values, multiplicities)]
            for i, p in enumerate(base):
                bit = 1 << i
                for m in masks:
                    if not m & bit:
                        x, y = sums[m], sums[m | bit]
                        sums[m], sums[m | bit] = x + y, (p - 1) * y - x
            for q, f in enumerate(factors):
                mean = sum(sign * (period // moduli[d])
                           for d, sign in retained.items() if d & q == q)
                assert sums[q] == prod(p - 1 for p in f) * mean
                counts["frequency_means"] += 1
    assert counts["negative"] > 0
    print(dict(counts))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    ps = primes(200)
    stats = Counter()
    previous = set()
    for j in range(3, 7):
        old = ps[:j]
        modulus = prod(old)
        reduced = [x for x in range(1, modulus) if gcd(x, modulus) == 1]
        gaps = {v - u for u, v in pairwise(reduced)}
        assert 2 in gaps and previous <= gaps
        previous = gaps
        for u, v in pairwise(reduced):
            for z in (3, 5, 7, 11):
                exercise(u, v, old, ps[j:], z, stats)
        print(modulus, "distinct gaps", sorted(gaps))
    assert stats["with_holes"] and stats["overlap"]
    print(dict(stats))
    sieve_checks(ps)


if __name__ == "__main__":
    main()
