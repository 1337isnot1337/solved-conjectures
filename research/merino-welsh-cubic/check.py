"""Exact comparisons for the two types of core edge. Standard library only."""
from fractions import Fraction as F
from math import isqrt


def log_bounds(x):
    """Enclose log(x) by the atanh series with a geometric tail."""
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    # Trim input denominators before the series via monotonicity.
    scale = 10**10
    a = int(x*scale)
    u = F(a-scale, a+scale)
    v = F(a+1-scale, a+1+scale)
    assert 0 <= u < v < F(6, 7)

    def approx(t):
        y = F(0)
        for i in reversed(range(64)):
            y = F(2, 2*i+1) + t*t*y
        return t*y

    return approx(u), approx(v) + 2*v**129/(129*(1-v*v))


def lo(x):
    return log_bounds(F(x))[0]


def hi(x):
    return log_bounds(F(x))[1]


def price(a):
    """A lower bound on H_a."""
    p = F(11, 20)
    q = 1-p
    d = p*hi(2*p)+q*hi(2*q)
    one = q**a
    two = a*p*q**(2*a-2)/2
    rest = 1-a*p/2+F(4, 1331)-one-two
    assert min(one, two, rest) >= 0
    eta = (a*d/2 + one*hi(F(4, 3)) + two*hi(F(8, 7))
           + rest*hi(F(16, 15)))
    return ((F(3, 2)+a)*lo(2) - eta - 2*(hi(C[a])-1))/6


def cost(w, i, j):
    """An upper bound on M(w; c_i, c_j)."""
    a, b = w/C[i], w/C[j]
    assert abs(a-b) < 1
    scale = 10**10
    root = 1+4*a*b
    n = isqrt(int(root*scale**2))
    t = (F(n, scale)-1)/2
    assert (1+2*t)**2 <= root < (1+2*t+F(1, scale))**2
    # log(1+t)-2t decreases on t >= 0.
    return hi(1+t)+a+b-2*t


C = (F(3, 2), F(1789, 1000), F(2221, 1000), F(2474, 1000))
T = (F(0), F(1468, 10000), F(1283, 10000), F(0))


def run():
    h = tuple(price(a) for a in range(4))
    for kind, sizes in (("bundle", (2, 3)), ("path", (1, 2, 3))):
        path = kind == "path"
        first = 0 if path else 1
        z = [h[a]+((0 if path else 3)-a)*T[a] for a in range(4)]
        for size in sizes:
            w = F(1, size) if path else F(size)
            adj = (size-2)*(hi(2) if size < 2 else lo(2))/2
            if path:
                adj += lo(F(2, size))
            gaps = {(i, j): z[i]+z[j]+adj-cost(w, i, j)
                    for i in range(first, first+3)
                    for j in range(i, first+3)}
            assert len(gaps) == 6
            assert min(gaps.values()) > F(1, 3000)
            print(kind, size, "minimum at", min(gaps, key=gaps.get),
                  "at least", int(min(gaps.values())*10**6), "millionths")
    print("All 30 comparisons exceed 1/3000.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run()
