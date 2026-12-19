"""Finite checks for the mean minimum proof. Run with python3 -I -B check.py."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def check_assignments():
    """Enumerate exact exponents, including the exclusion of square divisors."""
    primes = (5, 7, 11)
    shifts = (0, 1, 3)
    period = prod(primes) ** 2
    observed = Counter()
    for n in range(period):
        record = []
        for p in primes:
            hits = [i + 1 for i, h in enumerate(shifts) if (n + h) % p == 0]
            assert len(hits) <= 1
            if hits and (n + shifts[hits[0] - 1]) % (p * p) == 0:
                break
            record.append(hits[0] if hits else 0)
        else:
            observed[tuple(record)] += 1

    expected = Counter()
    choices = range(len(shifts) + 1)
    for record in product(choices, repeat=len(primes)):
        expected[record] = prod(
            p - 1 if i else p * (p - len(shifts)) for i, p in zip(record, primes)
        )
        d = prod(p for i, p in zip(record, primes) if i)
        assert d * expected[record] >= prod(p * (p - len(shifts)) for p in primes)
    assert expected == observed
    print(f"Checked {len(expected)} assignments over {period} residues")


def check_sieve():
    """Check the two grouped Bonferroni polynomials pointwise."""
    cutoffs = (2, 4, 6, 8)
    count = 0
    for events in product(range(12), repeat=len(cutoffs)):
        upper = [
            sum((-1) ** i * comb(e, i) for i in range(r + 1))
            for e, r in zip(events, cutoffs)
        ]
        gap = [
            comb(e, r + 1) * prod(upper[:j] + upper[j + 1 :])
            for j, (e, r) in enumerate(zip(events, cutoffs))
        ]
        assert prod(upper) - sum(gap) <= int(not any(events)) <= prod(upper)
        count += 1
    print(f"Checked {count} grouped sieve cases")


def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors.append(p)
            n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def check_cutoffs():
    """Use three nested cutoffs and test the divisor witness, with repetition."""
    factors = [prime_factors(n) for n in range(1, 5003)]
    cutoffs = (81, 9, 3)
    branches = Counter()
    repeated = False
    for start in range(5000):
        block = factors[start : start + 3]
        pool = [p for row in block for p in row if p > 3]
        selected = [prod(p for p in pool if p <= y) for y in cutoffs]
        total = prod(range(start + 1, start + 4))
        for cap in (4, 5, 7, 11, 25, 61, 149):
            j = next(i for i, s in enumerate(selected) if s <= cap**2)
            if not j:
                branches["first"] += 1
                continue
            if selected[j] > cap:
                branches["retained"] += 1
                continue
            y = cutoffs[j]
            band = [p for p in pool if y < p <= y * y]
            assert selected[j] * prod(band) == selected[j - 1] > cap**2
            d = 1
            for p in band:
                repeated |= (d % p == 0)
                d *= p
                if d > cap:
                    break
            assert cap < d <= cap * y**2 and total % d == 0
            branches["band"] += 1
    assert len(branches) == 3 and repeated
    print(f"Checked {sum(branches.values())} cutoffs, including {branches['band']} band witnesses")


def check_tilt():
    """Compare direct minima, level sums and integer rescalings of Poisson weights."""
    # Write b_i = 2^a_i and z_i = 2^t_i. The common active mean
    # on this log base is a_i * z_i, and the weights are t_i / a_i.
    examples = [((k,) * k, (1,) * k) for k in range(1, 6)]
    # Two active, one boundary and one strictly inactive coordinate.
    examples.append(((4, 8, 32, 36), (3, 2, 0, 0)))
    bound = 7
    count = 0
    for powers, changes in examples:
        k = len(powers)
        active = [i for i in range(k) if changes[i]]
        common = powers[0] * 2 ** changes[0]
        assert all(powers[i] * 2 ** changes[i] == common for i in active)
        assert all(powers[i] >= common for i in range(k) if i not in active)
        theta = [Fraction(t, a) for t, a in zip(changes, powers)]
        assert sum(theta) == 1
        smallest = min(theta[i] for i in active)
        # Exponential normalization cancels. Clear m! with the same
        # multiple in every coordinate, and take mean L = 3.
        weights = [3**m * (factorial(bound) // factorial(m)) for m in range(bound + 1)]
        direct = 0
        for vector in product(range(bound + 1), repeat=k):
            values = [a * m for a, m in zip(powers, vector)]
            loss = sum(t * m for t, m in zip(changes, vector)) - min(values)
            span = max(values[i] for i in active) - min(values[i] for i in active)
            assert loss * smallest.denominator >= span * smallest.numerator
            tilted = prod(weights[m] * 2 ** (t * m) for t, m in zip(changes, vector))
            raw = 2 ** min(values) * prod(weights[m] for m in vector)
            assert raw * (2**loss) == tilted
            direct += raw
            count += 1

        # Independently sum the weights of all vectors above each integer level.
        by_level = sum(weights) ** k
        for level in range(1, min(powers) * bound + 1):
            masses = [sum(weights[(level + a - 1) // a :]) for a in powers]
            by_level += 2 ** (level - 1) * prod(masses)
        assert by_level == direct
    print(f"Checked {count} tilted vectors and {len(examples)} level sums")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_assignments()
    check_sieve()
    check_cutoffs()
    check_tilt()
