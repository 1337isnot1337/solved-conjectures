"""Check the modular construction for sums with disjoint representations."""

from collections import Counter
from itertools import product
from random import Random


def disjoint_targets(weights):
    """Return the bit set of exact common sums of two disjoint subsets."""
    by_difference = {0: 1}
    for weight in weights:
        previous = by_difference
        by_difference = previous.copy()
        for diff, bits in previous.items():
            by_difference[diff + weight] = by_difference.get(diff + weight, 0) | (bits << weight)
            by_difference[diff - weight] = by_difference.get(diff - weight, 0) | bits
    return by_difference[0]


def disjoint_sum_pairs(weights):
    """Direct enumeration of sums of ordered disjoint subset pairs."""
    pairs = [(0, 0)]
    for weight in weights:
        old_pairs = pairs[:]
        pairs.extend((a + weight, b) for a, b in old_pairs)
        pairs.extend((a, b + weight) for a, b in old_pairs)
    return pairs


def check_relation_patterns():
    largest = 0
    for p in (2, 3, 5, 7, 11):
        for a, b, c, d in product(range(p), repeat=4):
            if (a == 0 and b == 0) or (c == 0 and d == 0):
                continue
            matches = sum((x + y) % p == 0 for x in (0, a, b) for y in (0, c, d))
            largest = max(largest, matches)
            assert matches <= 5, (p, a, b, c, d, matches)
    assert largest == 5


def check_corrections():
    rng = Random(1100)
    checked = 0
    for k in range(1, 9):
        for prime in (3, 7, 17):
            for _ in range(12):
                weights = [rng.randint(1, prime) for _ in range(k)]
                pairs = disjoint_sum_pairs(weights)
                exact = set(a for a, b in pairs if a == b)
                assert disjoint_targets(weights) == sum(1 << a for a in exact)
                residues = Counter(a % prime for a, b in pairs if a > 0 and b > 0
                                   and (a - b) % prime == 0)
                extra = [prime << i for i in range(k.bit_length())]
                repaired = disjoint_targets(weights + extra)
                for a, b in pairs:
                    if a > 0 and b > 0 and (a - b) % prime == 0:
                        assert repaired & (1 << max(a, b))
                repaired_residues = {s % prime for s in range(repaired.bit_length())
                                     if repaired & (1 << s)}
                assert set(residues) <= repaired_residues
                checked += 1
    return checked


if __name__ == "__main__":
    check_relation_patterns()
    print("Verified the five-pattern bound over the five tested prime fields")
    print(f"Verified the difference recurrence and modular repair on {check_corrections()} blocks")
