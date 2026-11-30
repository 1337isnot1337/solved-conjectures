"""Exact finite checks of correlation, multiplicity, and CDF comparisons."""

from collections import Counter
from fractions import Fraction
from random import Random


def verify_correlation(rng):
    q = rng.randrange(3, 25)
    a = [rng.randrange(q) for _ in range(rng.randrange(3, 55))]
    k = rng.randrange(1, q)
    pos = Counter(k * x % q for x in a)
    neg = Counter((-k * x) % q for x in a)
    pair = Counter(k * (x - y) % q for x in a for y in a)
    # Compare coefficient by coefficient in Z[z]/(z^q−1).
    conv = Counter()
    for x, m in pos.items():
        for y, n in neg.items():
            conv[(x + y) % q] += m * n
    assert pair == conv


def verify_palette_tv(rng):
    n = rng.randrange(2, 65)
    # A full oriented row uses n labels without repetitions.
    # Symmetry is not needed in the TV inequality.
    size = n + rng.randrange(n + 1)
    counts = Counter()
    for _ in range(n):
        counts.update(rng.sample(range(size), n))
    assert max(counts.values()) <= n
    # The actual palette comprises labels represented by at least one row.
    size = len(counts)
    tv = sum((max(Fraction(c, n * n) - Fraction(1, size), 0)
              for c in counts.values()), Fraction(0))
    assert tv <= Fraction(size - n, n)


def verify_shifted_cdf(rng):
    reference = [rng.randrange(60) for _ in range(rng.randrange(1, 90))]
    # Mix a perturbed projected law, then couple to an actual law.
    projected = reference.copy()
    j = rng.randrange(len(reference))
    for index in rng.sample(range(len(reference)), j):
        projected[index] = rng.randrange(60)
    shift = rng.randrange(9)
    actual = [x + rng.randint(-shift, shift) for x in projected]
    # After multiplying by the sample size, the additive CDF error is at most j.
    for t in (-10, 0, 10, 20, 40, 59, 65, 70):
        lo = sum(x <= t - shift for x in reference) - j
        hi = sum(x <= t + shift for x in reference) + j
        assert lo <= sum(x <= t for x in actual) <= hi


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(1000):
        verify_correlation(rng)
        verify_palette_tv(rng)
        verify_shifted_cdf(rng)
    print("Verified 3000 exact finite correlation, palette-TV, and CDF checks.")
