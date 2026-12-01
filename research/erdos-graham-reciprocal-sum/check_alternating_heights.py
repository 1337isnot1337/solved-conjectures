"""Replay the two-height construction and small exhaustive density counts."""

from collections import Counter
from fractions import Fraction
from math import gcd, prod


def factors(n):
    result = Counter()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            result[divisor] += 1
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        result[n] += 1
    return result


def next_multiplier(x, current, following):
    quotient, remainder = divmod(current * (x*x + 1), following)
    return None if remainder else quotient - x


def construct(low, high, steps):
    if not (0 < low < high and gcd(low, high) == 1 and steps >= 1):
        raise ValueError("expected distinct coprime positive heights and at least one step")
    heights = [low if j % 2 == 0 else high for j in range(steps + 1)]
    if any(p % 4 != 1 for p in factors(low * high)):
        raise ValueError("all prime divisors of both heights must equal one modulo four")

    # Each internal height costs its valuation in the forward divisions.
    precision_needed = Counter()
    for height in heights[1:-1]:
        precision_needed.update(factors(height))
    for p, exponent in factors(heights[-1]).items():
        precision_needed[p] += (exponent + 1) // 2

    seed, period = 0, 1
    for p, exponent in sorted(precision_needed.items()):
        modulus = p**exponent
        unit = next(t for t in range(1, p) if (t*t + 1) % p == 0)
        target = 0
        for j in range(steps - 2, -1, -1):
            current, following = heights[j:j+2]
            root = unit if following % p == 0 else -target % p
            precision = p
            while precision < modulus:
                precision = min(precision**2, modulus)
                error = current * (root*root + 1) - following * (root + target)
                derivative = 2 * current * root - following
                root = (root - error * pow(derivative, -1, precision)) % precision
            target = root
        seed += period * ((target - seed) * pow(period, -1, modulus) % modulus)
        period *= modulus

    seed += (high**2 + 2) * period
    denominator = low * seed - high
    assert gcd(low, denominator) == 1
    previous = 0
    for current, following in zip(heights, heights[1:]):
        term, remainder = divmod(denominator + following, current)
        assert remainder == 0 and term > previous
        assert term * current - denominator == following
        if 2 * (high - low) < low:
            assert term == (2 * denominator + 3 * current) // (2 * current)
        denominator *= term
        previous = term
    inverse_tail, remainder = divmod(denominator, heights[-1])
    assert remainder == 0 and inverse_tail + 1 > previous
    return seed


def check_density(low, high, steps):
    heights = [low if j % 2 == 0 else high for j in range(steps + 1)]
    terminal = prod(p**((e+1)//2) for p, e in factors(heights[-1]).items())
    period = terminal * prod(heights[1:-1])
    predicted = Fraction(1, terminal)
    for h in heights[1:-1]:
        predicted *= Fraction(2**len(factors(h)), h)
    survivors = 0
    for seed in range(period):
        x = seed
        for current, following in zip(heights[:-2], heights[1:-1]):
            x = next_multiplier(x, current, following)
            if x is None:
                break
        if x is not None and x % terminal == 0:
            survivors += 1
    assert Fraction(survivors, period) == predicted


if __name__ == "__main__":
    count = 0
    for low, high in ((5, 13), (17, 25), (37, 41), (65, 73), (401, 409)):
        for steps in range(1, 13):
            construct(low, high, steps)
            count += 1
    for m in (2, 4, 8, 10, 14, 16, 20):
        for steps in range(1, 11):
            construct(m*m + 1, m*m + 9, steps)
            count += 1
    for low, high, steps in ((1, 5, 5), (5, 13, 3), (5, 13, 4), (5, 17, 4),
                             (5, 13, 5), (13, 25, 3), (13, 73, 3)):
        check_density(low, high, steps)
    print(f"Verified {count} exact prefixes, their terminal fractions, and seven density counts.")
