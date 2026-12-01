"""Exact certificates for the cyclic binary digit theorem. Python standard library."""

from collections import defaultdict
from itertools import combinations, product
from math import isqrt, prod


FULL_GROUP_60 = (3, 5, 11, 13, 61)
OTHER_60 = (7, 31, 41, 151, 331, 1321)
EXTRA_180 = (19, 37)
ALL_PRIMES = FULL_GROUP_60 + OTHER_60 + EXTRA_180
SHARP_EXAMPLE = (0, 3, 47, 60, 95, 116, 120, 177)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def power_table(modulus, length):
    return tuple(pow(2, e, modulus) for e in range(length))


def zero_sums(max_exponent, weight, modulus):
    """All distinct supports with first bit 0 and binary sum divisible by modulus."""
    if weight == 1:
        if modulus == 1:
            yield (0,)
        return
    residues = power_table(modulus, max_exponent + 1)
    positions = range(1, max_exponent + 1)
    left_size = (weight - 1) // 2
    partial = defaultdict(list)
    for left in combinations(positions, left_size):
        partial[sum(residues[e] for e in left) % modulus].append(left)
    for right in combinations(positions, weight - 1 - left_size):
        needed = (-1 - sum(residues[e] for e in right)) % modulus
        for left in partial.get(needed, ()):
            if not left or left[-1] < right[0]:
                yield (0,) + left + right


def rotate_to_minimum(support, period):
    return min(tuple(sorted((e - origin) % period for e in support))
               for origin in support)


def check_periods():
    assert all(prime(p) for p in ALL_PRIMES)
    for p in FULL_GROUP_60 + OTHER_60:
        assert pow(2, 60, p) == 1
    for p in FULL_GROUP_60 + EXTRA_180:
        assert len(set(power_table(p, p - 1))) == p - 1
    allowed = []
    for p in OTHER_60:
        powers = power_table(p, 60)
        allowed.append((p, powers, set(powers)))

    seeds = {weight: set() for weight in range(1, 8)}
    modulus = prod(FULL_GROUP_60)
    for weight, patterns in seeds.items():
        for support in zero_sums(59, weight, modulus):
            if all(sum(table[e] for e in support) % p not in blocked
                   for p, table, blocked in allowed):
                patterns.add(rotate_to_minimum(support, 60))
    counts = [len(patterns) for patterns in seeds.values()]
    print("period 60 orbits by weight 1 through 7:", counts)
    assert counts == [0, 0, 0, 0, 0, 2, 12]

    # Undo cyclic carries to include every multiset which folds to a surviving word.
    for weight in range(1, 7):
        for support in seeds[weight]:
            for i, e in enumerate(support):
                duplicated = ((e - 1) % 60,) * 2
                split = support[:i] + support[i + 1:] + duplicated
                seeds[weight + 1].add(rotate_to_minimum(split, 60))

    modulus = prod(EXTRA_180)
    residues = power_table(modulus, 180)
    lift_counts = []
    for weight, patterns in seeds.items():
        tested = 0
        for pattern in patterns:
            for shifts in product(range(3), repeat=weight - 1):
                support = (pattern[0],) + tuple(
                    e + 60 * t for e, t in zip(pattern[1:], shifts))
                if len(set(support)) == weight:
                    tested += 1
                    assert sum(residues[e] for e in support) % modulus != 0
        lift_counts.append(tested)
    print("period 180 lifts tested:", lift_counts)
    assert lift_counts == [0, 0, 0, 0, 0, 486, 14580]

    example = sum(2 ** e for e in SHARP_EXAMPLE)
    for p in ALL_PRIMES:
        assert example % p not in power_table(p, p - 1)


def has_nonprime_difference(n, primes):
    for k in range(1, n.bit_length()):
        difference = n - (1 << k)
        if difference == 1 or any(difference > p and difference % p == 0 for p in primes):
            return True
    return False


def check_initial_interval():
    # In each band 2^low < n < 2^high the listed primitive-root primes are forced.
    # Their largest orders are <= low-1 and each p < 2^(low-1).
    bands = ((6, 13, ()), (13, 20, (3, 5, 11, 13)),
             (20, 37, (3, 5, 11, 13, 19)), (37, 61, (3, 5, 11, 13, 19, 37)))
    witness_primes = tuple(p for p in range(3, 500, 2) if prime(p))
    totals = []
    for low, high, forced in bands:
        for p in forced:
            assert p - 1 <= low - 1 and p < 2 ** (low - 1)
        count = 0
        for w in range(1, 8):
            for support in zero_sums(high - 1, w, prod(forced)):
                n = sum(1 << e for e in support)
                if n <= max(105, 2 ** low):
                    continue
                count += 1
                assert has_nonprime_difference(n, witness_primes), n
        totals.append(count)
    print("initial interval residual inputs checked:", totals)


if __name__ == "__main__":
    check_periods()
    check_initial_interval()
