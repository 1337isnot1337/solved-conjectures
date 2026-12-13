#!/usr/bin/env python3
"""Exact finite checks for the prescribed-scale criterion. Uses only Python 3."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random


def proper(a, b):
    return a != b and b % a == 0


def direct_width(n, mass):
    """Exhaust every subset. Do not assume the flow or the chain formula."""
    best = 0
    for mask in range(1 << n):
        members = [i + 1 for i in range(n) if mask >> i & 1]
        if any(proper(a, b) for a, b in combinations(members, 2)):
            continue
        best = max(best, sum(mass[t] for t in members))
    return best


def matching_deficit(n, mass):
    """Replace integer capacities by separate copies. Use augmenting paths."""
    items = [v for v in range(1, n + 1) for _ in range(mass[v])]
    neighbors = {
        u: [j for j, v in enumerate(items) if proper(u, v)]
        for u in set(items)
    }
    assigned = {}

    def augment(u, seen):
        for j in neighbors[u]:
            if j in seen:
                continue
            seen.add(j)
            if j not in assigned or augment(assigned[j], seen):
                assigned[j] = u
                return True
        return False

    for u in items:
        augment(u, set())
    return len(items) - len(assigned)


def check_finite():
    # Every nonempty set of cutoffs in {2,...,8}, with mixture weights
    # proportional to their sizes. Also test arbitrary integer capacities.
    count = 0
    for bits in product(range(2), repeat=7):
        if not any(bits):
            continue
        mass = [0] + [sum(bits[max(0, u - 2):]) for u in range(1, 9)]
        assert direct_width(8, mass) == matching_deficit(8, mass)
        count += 1
    for mults in product(range(3), repeat=6):
        mass = [0] + list(mults)
        assert direct_width(6, mass) == matching_deficit(6, mass)
        count += 1

    # At cutoffs 2,4 the equal mixture has deficiency 1/2, attained by
    # using {2,3} simultaneously. At 2,3 the equal-law optimization is
    # unnecessary, as {2,3} works and the first cutoff bounds the answer.
    for cutoffs in [(2, 3), (2, 4)]:
        n = max(cutoffs)
        w = [1, 0] if n == 3 else [1, 1]
        den = lcm(*cutoffs)
        mass = [0] + [sum(z * (den // x) for z, x in zip(w, cutoffs)
                          if u <= x) for u in range(1, n + 1)]
        assert 2 * matching_deficit(n, mass) == sum(mass)
        assert all(2 * sum(i <= x for i in [2, 3]) >= x for x in cutoffs)
        count += 1
    return count


def check_rounding():
    # Check averaging, its chain bound, the accounting in (2), and rank
    # marking separately. Small toy primes need not meet the asymptotic
    # estimates of the proof, so test the exact losses, not the final bound.
    rng = Random(892)
    n = 2400
    primes = [17, 19, 23, 29, 31, 37, 41]
    multipliers = [p * 2**a for p in primes for a in range(3)]
    norm = sum(Fraction(1, k) for k in multipliers)
    tags = [3, 5, 7, 11, 13]
    count = 0
    marked_count = 0
    for _ in range(24):
        # Convex combination of independently generated divisibility antichains.
        numerator = Counter()
        for _ in range(5):
            chosen = set()
            for m in rng.sample(range(2, n + 1), 260):
                if all(x % m and m % x for x in chosen):
                    chosen.add(m)
            numerator.update(chosen)
        f = [Fraction(numerator[i], 5) for i in range(n + 1)]
        g = {}
        for m in range(1, n // 16 + 1):
            g[m] = (sum((f[m*k] / k for k in multipliers if m*k <= n),
                        Fraction()) / norm if m % 2 else Fraction())
        longest = {}
        for m in g:
            longest[m] = g[m] + max((longest[u] for u in longest
                                     if proper(u, m)), default=0)
            assert longest[m] <= 1
        for x in [191, 509, 1024, 2039, n]:
            covered = sum(f[v] for v in range(1, x + 1)
                          if v % 8 and any(v % p == 0 for p in primes))
            bound = sum((2**j)*sum(g[m] for m in g if (2**j)*m <= x)
                        for j in range(4, 8))
            assert 2 * norm * bound >= covered
            count += 1
        threshold = Fraction(1, 5)
        # Rescale down to fit the particular chain maximum if this makes
        # more of the small example visible. Recheck before using any rank.
        scale = max(longest.values())
        if scale:
            threshold *= scale
        ranks = {}
        marked = {2}
        for m, w in g.items():
            if not w or w < threshold:
                continue
            r = 1 + max((ranks[u] for u in ranks if proper(u, m)), default=0)
            assert r <= len(tags)
            ranks[m] = r
            if all(m % p for p in tags):
                v = tags[r-1] * m
                assert v < 16*m and all(v % x and x % v for x in marked)
                marked.add(v)
                marked_count += 1
    assert marked_count > 0
    return count, marked_count


if __name__ == "__main__":
    print("Width and matching comparisons", check_finite())
    print("Averaging checks and marked products", *check_rounding())
