"""Finite arithmetic and order checks for short-rows.md and sequential.md.

Run with Python 3.11+ and assertions enabled. Only the standard library is used.
The truncated series checks are numerical diagnostics. None proves the bound.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction
from itertools import product
from math import comb
from random import Random


def smoothing():
    trials = 0
    with localcontext() as ctx:
        ctx.prec = 135
        eps = D("1e-78")
        for ell, t in product(map(D, (1, 2, 4, 8)), map(D, (1, 2, 5, 12))):
            rho = ell / (t + 1)
            r = 2 * ell
            # Use a backward sum to avoid subtracting a CDF close to 1.
            mass = [(-r).exp()]
            for j in range(1, 601):
                mass.append(mass[-1] * r / j)
            tail = D(0)
            f = {}
            for j in range(600, -1, -1):
                tail += mass[j]
                f[j] = (-t) ** j * tail
            for h in range(65):
                v = D(h) / 16
                u = rho * v
                p = (-u).exp()
                value = deriv = D(0)
                bessel = b = D(1)
                for j in range(500):
                    value += p * f[j]
                    deriv += rho * p * (f[j + 1] - f[j])
                    p *= u / (j + 1)
                    b *= -r * t * u / (j + 1) ** 2
                    bessel += b
                err = deriv + ell * value - (ell - rho) * (-u - r).exp() * bessel
                assert abs(err) < eps and abs(bessel) <= 1 + eps
                ref = (-ell * v).exp()
                assert abs(value - ref) <= (-r).exp() + eps
                assert abs(deriv + ell * ref) <= 2 * ell * (-r).exp() + eps
                trials += 1
    return trials


def covariance():
    # One batch comprises two independent triples of shared and private bits.
    # Signed functions need not be nonnegative or monotone.
    trials = 0
    for mask in product((0, 1), repeat=2):
        for t in (1, 2, 4, 7):
            f = (Fraction(1), -Fraction(2 * t, 3), Fraction(t**2, 5))
            a = ap = u = up = m = v = direct = means = means_p = 0
            for l, x, y, h, s, z in product((0, 1), repeat=6):
                A, Ap = f[l * mask[0] + x], f[l * mask[0] + y]
                B, Bp = f[h * mask[1] + s] - Fraction(2, 7), f[h * mask[1] + z] - Fraction(2, 7)
                a += A / 64
                ap += Ap / 64
                u += B / 64
                up += Bp / 64
                m += A * Ap / 64
                v += B * Bp / 64
                direct += A * B * Ap * Bp / 64
                means += A * B / 64
                means_p += Ap * Bp / 64
            b = v - u * up
            if not mask[0]:
                assert m == a * ap
            if not mask[1]:
                assert b == 0
            for r in (1, 2, 4, 7, 12):
                outside = sum(comb(r, i) * (u * up) ** (r-i) * b**i for i in range(1, r+1))
                inside = (m**r - (a * ap)**r) * (u * up)**r
                assert direct**r - (means * means_p)**r == m**r * outside + inside
                trials += 1
    return trials


def traverse(labels, groups):
    # Times are pairs (bin, offset). The label interval has unit width.
    # Check both possible orders in each group, including repeats and gaps.
    total = 0
    lo, hi = labels[-1][-1], labels[0][0]
    for first in [True, False]:
        group = [i for i, g in enumerate(groups) if g == first]
        for forward in (first, not first):
            bound = hi if forward else lo
            gaps = 0
            prev = None
            for i in (group if forward else reversed(group)):
                donor = (i, 0 if forward else len(labels[i]) - 1)
                tested = (i, len(labels[i]) - 1 if forward else 0)
                if prev is not None:
                    assert (prev < tested) == forward
                for j in range(1, len(labels[i]) - 1):
                    assert (donor < (i, j)) == forward
                x, y = labels[i][0], labels[i][-1]
                assert 0 <= x - y <= 1
                gaps += bound - y if forward else x - bound
                bound = x if forward else y
                prev = donor
                total += 1
            assert gaps <= hi - lo + len(group)
    return total


def orders():
    rng = Random(1531)
    trials = count = 0
    for n in range(1, 9):
        for g in product((False, True), repeat=n):
            for step in (1, 7, 19):
                labels = []
                for i in reversed(range(n)):
                    entries = [i * step + rng.randrange(2) for _ in range(rng.randrange(3, 8))]
                    labels.append(sorted(entries, reverse=True))
                count += traverse(labels, g)
                trials += 1
    return trials, count


if __name__ == "__main__":
    assert __debug__
    print("Poisson series checks", smoothing())
    print("exact covariance checks", covariance())
    print("order cases and bin visits", *orders())
