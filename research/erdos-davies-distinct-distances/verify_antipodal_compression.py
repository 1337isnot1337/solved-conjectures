"""Exact checks of the discrete tent correlation and near-diameter radial slope."""

from collections import Counter
from fractions import Fraction as F
from random import Random


def tent_check(rng):
    q = rng.randrange(20, 101)
    # A short arc in the cyclic analogue of normalized arclength.
    width = rng.randrange(1, q // 3)
    points = [rng.randrange(q) for _ in range(rng.randrange(1, 65))]
    counts = [sum((a - x) % q < width for a in points) for x in range(q)]
    diffs = Counter((a - b) % q for a in points for b in points)
    tent = Counter((u - v) % q for u in range(width) for v in range(width))
    assert sum(counts) == width * len(points)
    assert sum(c * c for c in counts) == sum(diffs[i] * t for i, t in tent.items())


def radial_check(rng):
    e = F(rng.randrange(1, 32), 1000)
    delta = e * e
    # Rational cosine of an angular point near the antipode.
    t = e * F(rng.randrange(-100, 101), 100)
    cos_beta = (t * t - 1) / (1 + t * t)
    r, r_prime = sorted(F(1, 2) + delta * F(rng.randrange(-100, 101), 100)
                        for _ in range(2))
    r_z = F(1, 2) + delta * F(rng.randrange(-100, 101), 100)
    d2 = r * r + r_z * r_z - 2 * r * r_z * cos_beta
    d2_prime = r_prime * r_prime + r_z * r_z - 2 * r_prime * r_z * cos_beta
    assert (r + r_z) ** 2 - d2 == 2 * r * r_z * (1 + cos_beta)
    assert d2 > (1 - 10 * delta) ** 2
    assert d2_prime - d2 >= r_prime - r
    # The first derivative with respect to angle is small in this pocket.
    assert 1 - cos_beta * cos_beta <= 4 * delta


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(1000):
        tent_check(rng)
        radial_check(rng)
    print("Verified 2000 exact tent-correlation and near-antipodal radial cases.")
