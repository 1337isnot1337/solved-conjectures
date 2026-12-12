"""Exact intersection-array sieve for REGULAR-THREE.md. Python >= 3.10."""
from math import gcd
from fractions import Fraction as F


def integral_multiplicities(n, d, h, b, c):
    """Trace tests on a monic cubic with at least one integral root."""
    t = b + c - d
    A = 2 - h + t
    B = (2 - h) * t - (d - 1) - b
    C = -(d - 1) * t - b

    def cubic(x):
        return ((x + A) * x + B) * x + C

    def root(lo, hi, sign):
        # One real root in the bracket, sign * cubic positive to its right.
        while lo < hi:
            mid = (lo + hi) // 2
            if sign * cubic(mid) < 0:
                lo = mid + 1
            else:
                hi = mid
        return lo if cubic(lo) == 0 else None

    if t <= 1:
        roots = [x for x in range(-d, d) if cubic(x) == 0]
    else:
        assert cubic(-d) <= 0 < cubic(-t) and cubic(-1) < 0 < cubic(d)
        roots = [x for x in (root(-d, -t, 1), root(-t, -1, -1), root(-1, d, 1))
                 if x is not None]
    if not roots:
        return None
    spectrum = []
    for x in roots:
        # Dividing by X-x leaves X^2 + R X + S.
        R = A + x
        S = B + x * R
        m, rem = divmod(n * (d + S) - (d*d + R*d + S), x*x + R*x + S)
        if rem or m < 1:
            return None
        spectrum.append((x, m))
    if len(spectrum) == 1:
        x, m = spectrum[0]
        j, rem = divmod(n - 1 - m, 2)
        if rem or j < 1 or d + x*m - j*(A + x):
            return None
    else:
        assert len(spectrum) == 3
        assert sum(m for x, m in spectrum) == n - 1
        assert d + sum(x*m for x, m in spectrum) == 0
        assert d*d + sum(x*x*m for x, m in spectrum) == n*d
    return spectrum


def sieve():
    survivors = []
    tests = 0
    for d in range(3, 2500):
        for h in range(1, 5):
            if d % h or d <= h:
                continue
            k2 = d * (d - h)
            base = 1 + d + k2
            for c in range((d + 1) // 2, d):
                # Require c | k2*b and n >= 2*(d*d-d+1).
                step = c // gcd(k2, c)
                first = ((2*(d*d-d+1) - 1 - base)*c // (step*k2) + 1) * step
                if first >= d:
                    continue
                lower = (d-c)**2 // c
                # A uniform multiplicity bound for this whole b interval.
                T = max(lower, first + c - d)
                w = max(0, T*(T+h-1) - d)
                if k2 + (d-h)*T*T + w*w > 6*d*k2:
                    continue
                for b in range(first, d, step):
                    n = base + k2*b // c
                    t = b + c - d
                    assert n >= 2*(d*d-d+1) and (n-base)*c == k2*b and t >= 0
                    T = max(t, lower)
                    w = max(0, T*(T+h-1) - d)
                    if h*T > d or d*(k2 + (d-h)*T*T + w*w) > 2*n*k2:
                        continue
                    tests += 1
                    spectrum = integral_multiplicities(n, d, h, b, c)
                    if spectrum is not None:
                        print((n, d, h, b, c), spectrum, flush=True)
                        survivors.append((n, d, h, b, c))
    print("Cubic tests", tests)
    return survivors


if __name__ == "__main__":
    assert __debug__, "run with assertions"
    assert F(3, 1) / (F(23, 100)**2 - F(1, 2500))**2 < 1250
    assert sieve() == [(35, 4, 1, 3, 2), (63, 6, 2, 4, 3),
                       (135, 8, 1, 5, 4), (506, 15, 1, 12, 9),
                       (819, 18, 2, 16, 9), (4394, 46, 1, 33, 30)]
    u, v, w = F(-19, 46), F(7, 46), F(-6, 46)
    assert F(16**2, 46) + (u-w*w)*(1-v)/(v-w)**2 == 1
