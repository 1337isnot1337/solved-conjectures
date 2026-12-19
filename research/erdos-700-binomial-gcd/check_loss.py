"""Check finite mixed-width boxes against the factorial valuation formula."""

from fractions import Fraction
from itertools import combinations
from math import prod


def valuation(n, k, p):
    total = 0
    m = n - k
    while n:
        n, k, m = n // p, k // p, m // p
        total += n - k - m
    return total


def test(primes, a, b, narrow):
    # Use either full widths or one digit of width near p^(-1/4) per base.
    moduli = [p ** (a + b) for p in primes]
    period = prod(moduli)
    n = 0
    for i, (p, q) in enumerate(zip(primes, moduli, strict=True)):
        width = p if narrow is None else min(x for x in range(1, p + 1) if x**4 >= p**3)
        j = a + ((narrow or 0) + i) % b
        residue = q - p**a - (p - width) * p**j
        if a > 1:
            residue += p
        n += residue * (period // q) * pow(period // q, -1, q)
    n %= period
    m = prod(primes) ** a
    widths = {(p, j): Fraction(1 + n // p ** (a + j - 1) % p, p)
              for p in primes for j in range(1, b + 1)}
    top = min(widths[p, b] for p in primes)
    limit = min(primes) ** (b - a * (len(primes) - 1)) * top / 2 ** (a * len(primes) + 3)
    trials = hits = boundaries = 0
    for h in range(1, (limit.numerator - 1) // limit.denominator + 1):
        k = h * m
        in_box = all(0 < Fraction(k, p ** (a + j)) % 1 < widths[p, j]
                     for p in primes for j in range(1, b))
        # A zero fractional part requires p dividing h. Lucas allows this
        # boundary even though the open box excludes it.
        valid = all(valuation(n, k, p) == 0 for p in primes)
        if not (1 < k <= n // 2 and k <= min(primes) ** (a + b)):
            raise ValueError((primes, k, n))
        if in_box and not valid:
            raise ValueError((primes, h, k))
        if valid and not in_box and all(h % p for p in primes):
            raise ValueError(("unexpected boundary", primes, h))
        trials += 1
        hits += in_box
        boundaries += valid and not in_box
    return trials, hits, boundaries


if __name__ == "__main__":
    for t, a, b in [(2, 1, 3), (2, 2, 4), (3, 1, 4)]:
        values = [test(ps, a, b, s) for ps in combinations((53, 59, 61, 67, 71), t)
                  for s in (None, *range(b))]
        totals = [sum(x) for x in zip(*values)]
        print(t, a, b, len(values), *totals, sum(v[1] == 0 for v in values))
