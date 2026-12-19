"""Small exact checks of the barrier-height sieve and extreme-value model."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, log, log2, prod

PRIMES = (5, 7, 11, 13)
PERIOD = prod(PRIMES)


def pair_model(d):
    """Unnormalized coefficients of the joint polynomial over one period."""
    counts = {(0, 0): 1}
    for p in PRIMES:
        if d % p:
            local = [(0, 0, p - 2), (1, 0, 1), (0, 1, 1)]
        else:
            local = [(0, 0, p - 1), (1, 1, 1)]
        out = Counter()
        for (i, j), v in counts.items():
            for a, b, w in local:
                out[i + a, j + b] += v * w
        counts = out
    return counts


def check_pairs():
    # All choices of shared primes, including both extremes.
    weights = [sum(n % p == 0 for p in PRIMES) for n in range(PERIOD)]
    for shared in product((False, True), repeat=len(PRIMES)):
        d = prod(p for p, common in zip(PRIMES, shared) if common)
        direct = Counter((weights[n], weights[(n - d) % PERIOD]) for n in range(PERIOD))
        assert direct == pair_model(d)
        a = sum(Fraction(1, p - 2) for p in PRIMES)
        b = sum(Fraction(1, p - 1) for p in PRIMES if d % p == 0)
        for t in range(len(PRIMES) + 1):
            bound = sum(b**k / factorial(k) * (a**(t-k) / factorial(t-k))**2
                        for k in range(t + 1))
            assert direct[t, t] <= direct[0, 0] * bound
    # Test the averaged product step with positive rational local coefficients.
    for n in (2, 5, 12, 31, 102, 400):
        lhs = sum(2 * (n - d) * prod(Fraction(p + 3, p) for p in PRIMES if d % p == 0)
                  for d in range(1, n))
        rhs = n**2 * prod(1 + Fraction(3, p*p) for p in PRIMES)
        assert lhs <= rhs


def check_sieve():
    # Test the product lower bound even when several groups exceed their cutoffs.
    for events in product(range(10), repeat=3):
        upper, correction = [], []
        for e, r in zip(events, (2, 4, 6)):
            upper.append(sum((-1)**i * comb(e, i) for i in range(r + 1)))
            correction.append(comb(e, r + 1))
        lower = prod(upper) - sum(c * prod(upper[:i] + upper[i+1:])
                                  for i, c in enumerate(correction))
        assert lower <= int(not any(events)) <= prod(upper)


def check_poisson():
    # Check the exact mass at the maximum under a moving threshold.
    # Independent coordinates have Poisson probabilities proportional to 3^k/k!
    # on the finite state space 0..6. Clear all denominators.
    weights = [3**k * factorial(6) // factorial(k) for k in range(7)]
    direct = Counter()
    for values in product(range(7), repeat=4):
        peak = max(z - h for h, z in enumerate(values, 1))
        direct[peak] += prod(weights[z] for z in values)
    total = 0
    for k in range(-1, 6):
        total += direct[k]
        assert total == prod(sum(weights[:k + h + 1]) for h in range(1, 5))
    assert total == sum(weights)**4


def constants():
    lo, hi = 2.0, 6.0
    for _ in range(64):
        alpha = (lo + hi) / 2
        if alpha * log(alpha / 2) > alpha - 1:
            hi = alpha
        else:
            lo = alpha
    r = log2(alpha)
    kappa, beta = alpha * log(2), 1 / (2 * (r - 1))
    assert abs((r - 1) * kappa - (alpha - 1)) < 1e-12
    print(f"Divisor exponents {kappa:.9f} and {beta:.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    check_pairs()
    check_sieve()
    check_poisson()
    constants()
    print("Passed 16 residue patterns, 6 averages, 1000 sieve cases and 2401 moving-threshold vectors")
