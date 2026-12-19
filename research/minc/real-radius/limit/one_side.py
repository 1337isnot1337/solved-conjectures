"""Rational bounds for the one-sided Gaussian inequality. No external libraries."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

A = Q(20, 3)
D = 10**13
PI = Q(314159265, 10**8)


def up(x, units=D):
    return Q(-(-x * units // 1), units)


def root(x):
    return Q(isqrt(int(x * D**2)), D)


@lru_cache(None)
def cosine(t):
    # cos(pi t), 0 <= t <= 1. Alternating Taylor bounds.
    assert 0 <= t <= 1
    p = PI*t
    a = sum((-1)**k * p**(2*k) / factorial(2*k) for k in range(11))
    return -up(-a + p**22/factorial(22) + Q(1, 10**8)), up(a)


def decay(x, upper):
    """Bound exp(-x) by repeated squaring with outward rounding."""
    assert x >= 0
    n = 2**16
    if upper:
        y = -((-D*n) // (n+x))
        for _ in range(16):
            y = -(-y*y // D)
    else:
        y = max(0, D*(n-x) // n)
        for _ in range(16):
            y = y*y // D
    return Q(y, D)


def slopes(points):
    last = 0
    for (x, y), (z, w) in zip(points, points[1:]):
        slope = (w-y)/(z-x)
        yield x, slope-last
        last = slope


def segments():
    # Lower chords for the cosine part and the linear continuation.
    n = 40
    x = [A*j/n for j in range(n)]
    data = [(s, root(1+s)*cosine(s/(2*A))[0]) for s in x]
    data[0] = (Q(0), Q(1))
    first = list(slopes(data + [(A, 0), (A+1, -Q(33, 50))]))
    # Tangents to (s-A)/(s+2) for s >= A. Store changes of slope.
    u = A+2
    second = [(A, 1/u)]
    for _ in range(20):
        v = u*Q(6, 5)
        second.append((2*u*v/(u+v)-2, (A+2)*(1/v**2-1/u**2)))
        u = v
    second.append((2*u-2, -(A+2)/u**2))
    return first, second


def planar():
    first, second = segments()

    def integral(m):
        if m == 0:
            return Q(1)
        assert 0 < m < 2
        t = m/(1-m/2)
        value = 1 + m*sum(b*decay(x/m, b < 0) for x,b in first)
        value -= t/(1-m/2)*sum(b*decay(x/t, b > 0) for x,b in second)
        return -up(-value, 10**6)

    n = 32
    lo, hi = cosine(Q(1, n))
    for a, b in [(Q(81, 100), 0), (Q(81, 100), Q(19, 100))]:
        values = []
        for j in range(n//2):
            c1, c2 = cosine(Q(2*j+1, n))
            lower = max(-1, min(c1/lo, c1/hi))
            upper = min(1, max(c2/lo, c2/hi))
            values.append(min(integral(a+b+(a-b)*z) for z in (lower, upper)))
        result = sum(values)/len(values)
        print('Planar lower bound', (a, b), result)
        assert result > Q(201, 200)


def circle():
    # Bound the angular mean on a rectangle by the largest integrand.
    n, m = 32, 32
    rows = []
    for i in range(m+1):
        total = 0
        for j in range(n):
            x = cosine(Q(j+1, n))[0]
            y = cosine(Q(j, n))[1]
            if i < m:
                u = Q(i+1, m)
                z = max(0, Q(i, m)+x) + min(0, u+y)
                t = 4*z*z/(1+Q(8, 3)*u*max(0, z))
            else:
                z = max(0, 1+x)
                t = min(Q(3, 2), 4*z*z/(1+Q(8, 3)*z))
            total += decay(t, True)
        rows.append(total/n)
    print('Circle upper bound', max(rows))
    assert max(rows) < Q(11, 20)


def curvature(s):
    if s <= 1:
        q = (1-s/2)/(1+s/2)**2-Q(33, 68)*s
        return -q*(1-s/2) if q >= 0 else -q
    a, b = Q(1, 8)+s/30, Q(9, 8)

    def good(c, a, b):
        return c >= a and 4*(c-a)*(1/s+c/32) >= (b-c/4)**2

    left, right = 0, 200
    while right-left > 1:
        i = (left+right)//2
        c = Q(i, 100)
        if good(c, a, b) or good(c, 1, 1):
            right = i
        else:
            left = i
    return Q(right, 100)


def transverse():
    n = 100
    upper = [Q(798, 1000)*decay(Q(i*i, 2*n*n), True) for i in range(4*n+1)]
    lower = [Q(797, 1000)*decay(Q(i*i, 2*n*n), False) for i in range(4*n+1)]
    losses = []
    for j in range(6, 38):
        a, b = Q(j, 200), Q(j+1, 200)
        value = upper[-1]/2
        for i in range(1, 4*n+1):
            c = curvature(Q(i*i, n*n)*(1-a)/a)
            value += c*(upper[i-1] if c > 0 else lower[i])/n
        losses.append(up((root(b)+Q(1, D)) *
                         (max(Q(0), value)/2+Q(11, 20)*Q(1415, 1000)*b/(1-b)), 10**7))
    print('Transverse loss upper bound', max(losses))
    assert max(losses) < Q(1, 5)
    assert Q(181, 100)*decay(Q(81, 200), False) > Q(241, 200)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    planar()
    circle()
    transverse()
