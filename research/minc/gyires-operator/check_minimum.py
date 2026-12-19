"""Rational replay for the minimum Fischer norm obstruction, Python 3.9+."""
from fractions import Fraction as F
from math import lcm
from check import permanent


def block(t, delta):
    b = t*t/3
    c = 8*t**4 * (1-delta)**2/81
    return (6*b**3 + b*c, 18*b*b+c, 9*b, F(1))


def norm(t, delta, m):
    a = block(t, delta)
    den = lcm(*(v.denominator for v in a))
    nums = [int(x*den) for x in a]
    # The common complex Gaussian contributes (1-t^2)*|g|^2/(3m).
    z = (1-t*t)/(3*m)
    q = [1]
    for _ in range(m):
        r = [0]*(len(q)+3)
        for i, x in enumerate(q):
            for j, y in enumerate(nums):
                r[i+j] += x*y
        q = r
    ans = F(q[-1])
    for k in reversed(range(1, len(q))):
        ans = ans * k * z + q[k-1]
    return ans/den**m


def direct(t, delta, m):
    n = 3*m
    block_rows = [[2, 1, 0], [1, 1, 1], [0, 1, 2]]
    weights = [1-delta, 1+2*delta, 1-delta]*m
    A = [[(1-t)/n + (t*block_rows[i%3][j%3]/3 if i//3 == j//3 else 0)
          for j in range(n)] for i in range(n)]
    gram = [[sum(x*y*w for x, y, w in zip(r, c, weights))
             for r in A] for c in A]
    return permanent(gram)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    d = F(1, 24)
    scale = (1-d)**2 * (1+2*d)
    one, zero = F(1), F(0)
    ratio = block(one, d)[0] / block(one, zero)[0] / scale
    assert ratio == F(212016, 213187) < 1
    for m in (1, 2, 3):
        for t in (one, F(9, 10), F(1, 4)):
            for delta in (zero, d):
                assert direct(t, delta, m) == norm(t, delta, m)
    print("Direct-sum ratio and 18 comparisons with direct permanents passed")
    t, m = F(9, 10), 200
    assert (1-t)/(3*m) == F(1, 6000)
    ratio = norm(t, d, m) / norm(t, zero, m) / scale**m
    assert F(3363, 10000) < ratio < F(3364, 10000) < F(17, 50) < F(4, 11)
    print("At order 600 the scaled ratio lies strictly between 0.3363 and 0.3364")
