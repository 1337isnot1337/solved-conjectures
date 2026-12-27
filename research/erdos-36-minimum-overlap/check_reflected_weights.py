"""Exact certificates for reflected-weights.md. Standard library only."""

import sys
from fractions import Fraction as F
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_real_exchange_cutoff import (
    A,
    K,
    N,
    check_word,
    corr,
    exchange,
    require,
    slope,
)

I = (-6, -5, -4, -3, -2, -1, 7, 8, 9, 10)
J = (1, 2, 3, 4, 5, 6, 30, 31, 32, 33)
# Descending powers of z. This is the determinant, not its negative.
POLY = (
    -6017206024,
    28725168075,
    52257704237,
    -69224140825,
    2008295339,
    974437502,
    -24923413,
)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        require(self.lo <= self.hi, "ordered interval")

    def __add__(self, v):
        v = box(v)
        return Interval(self.lo + v.lo, self.hi + v.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        v = box(v)
        ends = [i * j for i in (self.lo, self.hi) for j in (v.lo, v.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = box(v)
        require(v.lo * v.hi > 0, "nonzero divisor")
        return self * Interval(1 / v.hi, 1 / v.lo)


def box(v):
    return v if isinstance(v, Interval) else Interval(v)


def horner(c, z):
    y = 0
    for a in c:
        y = y * z + a
    return y


def root():
    lo, hi = F(898945254448, 10**12), F(898945254449, 10**12)
    require(horner(POLY, lo) < 0 < horner(POLY, hi), "bracket")
    require(
        horner([x * (6 - i) for i, x in enumerate(POLY[:-1])], Interval(lo, hi)).lo > 0,
        "increasing",
    )
    for _ in range(60):
        mid = (lo + hi) / 2
        if horner(POLY, mid) < 0:
            lo = mid
        else:
            hi = mid
    return Interval(lo, hi)


def det(B):
    # Fraction-free elimination, including exact division checks.
    B = [list(row) for row in B]
    sign = prev = 1
    n = len(B)
    for h in range(n - 1):
        i = next((i for i in range(h, n) if B[i][h]), None)
        if i is None:
            return 0
        if i != h:
            B[i], B[h] = B[h], B[i]
            sign = -sign
        piv = B[h][h]
        for i in range(h + 1, n):
            for j in range(h + 1, n):
                val = piv * B[i][j] - B[i][h] * B[h][j]
                B[i][j], rem = divmod(val, prev)
                require(rem == 0, "exact division")
        prev = piv
    return sign * B[-1][-1]


def column(a, s, z):
    return [v + z * w for v, w in zip(exchange(a, s), exchange(a, len(a) - s))]


def weights(z):
    matrices = [
        [[slope(A, k, column(A, s, t)) for s in J] for k in I] for t in range(11)
    ]
    # Compare degree at most ten at eleven points.
    for t, B in enumerate(matrices):
        require(det(B) == horner(POLY, t), "determinant identity")
    # Cofactors have degree at most nine. Evaluate by Lagrange interpolation.
    basis = [prod((z - j) / (t - j) for j in range(10) if j != t) for t in range(10)]

    def cofactor(i, j):
        return (-1) ** (i + j) * sum(
            c * det([r[:j] + r[j + 1 :] for r in B[:i] + B[i + 1 :]])
            for c, B in zip(basis, matrices[:10])
        )

    def normalize(v):
        total = sum(v)
        u = [x / total for x in v]
        require(min(x.lo for x in u) > 0, "positive null vector")
        return u

    x = normalize([cofactor(9, j) for j in range(10)])
    p = normalize([cofactor(i, 9) for i in range(10)])
    return x, p


def combine(coeff, columns):
    return [
        sum(weight * v for weight, v in zip(coeff, row, strict=True))
        for row in zip(*columns, strict=True)
    ]


def average(p, value):
    return sum(weight * value(k) for weight, k in zip(p, I, strict=True))


def check_dual(p, z):
    require(all(k - 1 in K or k + 1 in K for k in I), "support on intervals")
    require(slope(A, -6, exchange(A, 1)) < 0, "short transfer")
    require(
        A[0] == A[-1] and all(not any(exchange(A, N - i)) for i in range(1, 5)),
        "null tails",
    )
    for s in range(1, N):
        v = column(A, s, z)
        require(sum(t * (1 - 2 * a) for t, a in zip(v, A)).lo > 0, "no other nulls")
        if s not in J and s < N - 4:
            d = average(p, lambda k, v=v: slope(A, k, v))
            require(d.lo > 0, ("dual slack", s))
    # At 36..39 and 1..4 use proportionality and the null equations.


def check_profile(a, f, p, scale):
    for k in range(scale * min(K), scale * max(K) + 1):
        if k % scale == 0 and k // scale in I:
            continue  # equality by the null equations and cell averaging
        if corr(a, [1 - x for x in a], k) == 8 * scale:
            require(slope(a, k, f).hi < 0, ("active slack", scale, k))
    return average(p, lambda k: corr(f, f, k * scale)) / scale


def check_rates(z, x, p):
    u = combine(x, [column(A, s, z) for s in J])
    mass = sum(v * (1 - 2 * a) for a, v in zip(A, u))
    deriv = combine(x, [exchange(A, N - s) for s in J])
    beta = average(p, lambda k: slope(A, k, deriv))
    require(mass.lo > 0 and beta.lo > 0, "transversality")
    q = check_profile(A, u, p, 1)
    require(q.lo > 0, "positive quadratic")
    rate = mass * beta / q
    require(F(23813, 1000) < rate.lo <= rate.hi < F(23814, 1000), "integer rate")
    coeff = dict(zip([2 * s for s in J], x))
    for i, count in zip(
        [0, 1, 2, 3, 4, 5, 30, 31, 32], [17, 19, 23, 21, 18, 9, 15, 11, 5], strict=True
    ):
        coeff[2 * i + 1] = F(count, 200)
        for s in (2 * i, 2 * i + 2):
            if s:
                coeff[s] -= F(count, 400)
    require(min(box(v).lo for v in coeff.values()) > 0, "retained columns")
    doubled = [v for v in A for _ in range(2)]
    half = combine(list(coeff.values()), [column(doubled, s, z) for s in coeff])
    q2 = check_profile(doubled, half, p, 2)
    r2 = mass * beta / q2
    require(
        q2.lo > q.hi and F(23229, 1000) < r2.lo <= r2.hi < F(23230, 1000),
        "half-cell comparison",
    )
    # Sixth-cell witness supplied in issue #1278, comment 8094751251.
    coeff = dict(zip([6 * s for s in J], x, strict=True))
    for i, count in zip(
        [2, 8, 9, 15, 21, 22, 27, 28, 32, 33, 182, 188, 195],
        [9974, 4123, 6249, 12031, 8146, 2480, 7139, 78, 921, 1816, 7520, 8103, 4620],
        strict=True,
    ):
        j, rem = divmod(i, 6)
        coeff[i] = F(count, 100000)
        if j:
            coeff[6 * j] -= coeff[i] * (6 - rem) / 6
        coeff[6 * (j + 1)] -= coeff[i] * rem / 6
    require(min(box(v).lo for v in coeff.values()) > 0, "sixth-cell weights")
    refined = [v for v in A for _ in range(6)]
    sixth = combine(list(coeff.values()), [column(refined, s, z) for s in coeff])
    q6 = check_profile(refined, sixth, p, 6)
    r6 = mass * beta / q6
    require(
        q6.lo > q2.hi and F(23127733, 10**6) < r6.lo <= r6.hi < F(23127734, 10**6),
        "sixth-cell comparison",
    )
    print("integer rate in (23.813, 23.814), real upper bound below 23.128")


def finite_move():
    u = combine([2, 1, 1, 1], [column(A, s, 1) for s in [1, 2, 4, 8]])
    f = [11 * a + v for a, v in zip(A, u)]
    require(min(f) >= 0 and max(f) <= 11 and sum(f) == 220, "finite box and mass")
    C = {k: corr(f, [11 - v for v in f], k) for k in range(1 - N, N)}
    require(
        max(C.values()) == 964 and [k for k in C if C[k] == 964] == [-4, 8, 9, 10],
        "full peak",
    )
    print("paired finite move", F(964, 121))


if __name__ == "__main__":
    check_word()
    critical = root()
    right, left = weights(critical)
    check_dual(left, critical)
    check_rates(critical, right, left)
    finite_move()
