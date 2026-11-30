"""Exact checks for the first-order expansion and endpoint weighting."""

from collections import Counter
from fractions import Fraction as F
from random import Random


def check(rng):
    e = F(rng.randrange(1, 30), 1000)
    delta = e**2
    r0 = F(1, 2)
    zp, zq, t = (F(rng.randrange(-100, 101), 100) for _ in range(3))
    rp, rq = r0 + delta*zp, r0 + delta*zq
    cv = (1 - delta*t*t) / (1 + delta*t*t)
    # Here the signed deviation from antipodality is 2 arctan(e*t).
    dist2 = rp*rp + rq*rq + 2*rp*rq*cv
    prediction = zp + zq - r0*t*t
    squared_proxy = (dist2 - 4*r0*r0) / (4*r0*delta)
    assert abs(squared_proxy - prediction) <= 10*delta

    q = rng.randrange(12, 54)*2
    n = rng.randrange(4, 55)
    angles = [rng.randrange(q) for _ in range(n)]
    k = rng.randrange(1, q//5)
    pairs = [(i, j) for i, x in enumerate(angles) for j, y in enumerate(angles)
             if abs((x-y) % q - q//2) <= k]
    degree = Counter(i for i, _ in pairs)
    assert degree == Counter(j for _, j in pairs)
    if pairs:
        tv = sum(abs(F(degree[i], len(pairs)) - F(1, n))
                 for i in range(n))/2
        mean_degree_error = F(sum(abs(n*degree[i] - len(pairs))
                                  for i in range(n)), n*n)
        assert tv == mean_degree_error / (2*F(len(pairs), n))


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(1200):
        check(rng)
    print("Verified 1200 exact near-diameter expansions and endpoint weights.")
