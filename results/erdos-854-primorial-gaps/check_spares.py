"""Exact checks for the same-level transfer. Run with check.py present."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from math import gcd, prod

from check import primes


def maximum_gap(prime_list):
    modulus = prod(prime_list)
    units = (u for u in range(1, modulus) if gcd(u, modulus) == 1)
    left, right = max(pairwise(units), key=lambda ab: ab[1] - ab[0])
    return left, right


def alignment(small, pool, seed, stats):
    """Test the progression lemma alone, in a window spanning several periods."""
    b = prod(small)
    left, right = maximum_gap(small)
    h = right - left
    c = {p: (seed**2 + seed*pow(p, 2, 13) + p//2) % p for p in small + pool}
    length = h * min(pool) - 2
    n = 3 * b * max(pool) + length + seed
    windows = n - length + 1
    hits = Counter()
    lower = 0
    for q in pool:
        # The desired class b_p for the small gap is -left mod p.
        period = q*b
        a = next(a for a in range(c[q], period, q)
                 if all((a-c[p]-q*left) % p == 0 for p in small))
        assert all(any((a+j*q) % p == c[p] for p in small) for j in range(1, h))
        good = {(a+j) % period for j in range(1, q*h-length+1)}
        assert len(good) == q*h-length
        for w in range(1, windows+1):
            if w % period in good:
                hits[w] += 1
                assert all(any(t % p == c[p] for p in small)
                           for t in range(w+(c[q]-w) % q, w+length, q))
        lower += (q*h-length)*(windows//period)
        stats['periods'] += 1
    assert sum(hits.values()) >= lower
    assert max(hits.values()) * windows >= lower
    stats['certified_windows_with_repetitions'] += sum(hits.values())


def interval_check(prime_list, stats, gap=None):
    """Check simultaneous removals and the private-hit inequality on real covers."""
    left, right = gap or maximum_gap(prime_list)
    cover = {t: frozenset(p for p in prime_list if t % p == 0)
             for t in range(left+1, right)}
    assert all(cover.values())
    # Test both a small cutoff and the upper half for more varied finite examples.
    for cutoff in (3, prime_list[-1]//2):
        low = {p for p in prime_list if p <= cutoff}
        high = set(prime_list)-low
        for i, j in combinations(range(left+1, right+1), 2):
            sets = [cover[t] for t in range(i, j)]
            spare = {q for q in high if all(q not in z or z & low for z in sets)}
            assert all(z-spare for z in sets)
            stats['actual_windows'] += 1
            stats['multiple_spares'] += int(len(spare) >= 2)
            free = {q for q in high if frozenset([q]) not in sets}
            potential = sum(z <= free for z in sets)
            for s in range(1, len(free)+1):
                costs = [sum(z <= set(group) for z in sets)
                         for group in combinations(free, s)]
                assert Fraction(sum(costs), len(costs)) <= potential*Fraction(s, len(free))**2
                stats['removal_sets'] += len(costs)
                stats['positive_loss'] += sum(v > 0 for v in costs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    counts = Counter()
    for seed in range(5):
        for z in (3, 5, 7):
            alignment(primes(z), [11, 13, 17, 19], seed, counts)
    for x in (5, 7, 11, 13, 17):
        interval_check(primes(x), counts)
    # 35 is jointly covered by 5 and 7 and by neither 2 nor 3.
    interval_check(primes(7), counts, (31, 37))
    assert counts['positive_loss'] > 0 and counts['multiple_spares'] > 0
    print(dict(sorted(counts.items())))
