"""Small-period exact checks of the two matching arguments. Python 3.12+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod


def primes(n):
    return [p for p in range(2, n + 1) if all(p % j for j in range(2, p))]


def matches(rows):
    """Find distinct representatives by ordinary augmenting paths."""
    owner = {}

    def augment(i, seen):
        for x in rows[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False

    return all(augment(i, set()) for i in range(len(rows)))


def check_integer_rows(n):
    ds = range(1, n + 1)
    period, primorial = lcm(*ds), prod(primes(n))
    for d in ds:
        counts = Counter((m // d) % primorial for m in range(period**2))
        assert len(counts) == primorial
        assert set(counts.values()) == {period**2 // primorial}

    # Weight 2^omega on the indicated squarefree divisors.
    weights = {d: 2 ** sum(d % p == 0 for p in primes(n))
               for d in ds if d > n // 2 and primorial % d == 0}

    def capacity(x):
        return max((w for d, w in weights.items() if x % d == 0), default=0)

    direct = Fraction(sum(map(capacity, range(period))), period)
    by_radical = sum(
        Fraction(capacity(b), prod(p - 1 for p in primes(n) if b % p == 0))
        for b in range(1, primorial + 1) if primorial % b == 0
    ) * prod(Fraction(p - 1, p) for p in primes(n))
    assert direct == by_radical

    for m in range(period):
        for h in range(n, 2 * n + 1):
            rows = [range(m + d - m % d, m + h + 1, d) for d in ds]
            if matches(rows):
                assert sum(map(capacity, range(m + 1, m + h + 1))) >= sum(weights.values())
        for length in (1, 2, 4, 8):
            reps = []
            for d in ds:
                y = next((m // d + j for j in range(1, length + 1)
                          if gcd(m // d + j, primorial) == 1), None)
                if y is not None:
                    reps.append(d * y)
            assert len(reps) == len(set(reps))
            assert all(m < x <= m + n * length for x in reps)


def check_prime_rows(n):
    ps = primes(n)
    period = prod(ps)
    for h in range((3 * n + 1) // 2, 2 * n + 1):
        pairs = 0
        for m in range(period):
            rows = [range(p - m % p, h + 1, p) for p in ps]
            forced = Counter(row[0] for row in rows if len(row) == 1)
            collisions = sum(k * (k - 1) // 2 for k in forced.values())
            pairs += collisions
            if collisions:
                assert not matches(rows)
            # Independently check the first-pair subgraph by Hall on all subsets.
            short = [row[:2] for row in rows]
            feasible = all(len(set().union(*subset)) >= r
                           for r in range(1, len(ps) + 1)
                           for subset in combinations(short, r))
            assert matches(short) == feasible
            if feasible:
                assert matches(rows)

        formula = sum(Fraction(max(0, 2 * min(p, q) - h), p * q)
                      for p, q in combinations(ps, 2))
        assert Fraction(pairs, period) == formula


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for size in range(2, 8):
        check_integer_rows(size)
    for size in range(2, 14):
        check_prime_rows(size)
    print("Exact period checks passed for integer rows 2..7 and prime rows 2..13.")
