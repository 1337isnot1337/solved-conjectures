"""Exact finite checks for the large-digit argument. Run with check.py present."""

from fractions import Fraction

from check import before, labels


def mixed(w, a, b):
    def cost(add):
        return min(w[c] + add.count(c) for c in range(3))

    return cost(a+b) - cost(a) - cost(b) + cost(())


def direct(u, v, i, j):
    assert 0 <= i < u and 0 < j < v
    w = [1, 0, 0]
    for t in range(1, j+v+i*v//u+1):
        for x in range((i+u-(t-j)*u//v) % 3):
            for c in labels(x, t):
                w[c] += 1
    return mixed(w, labels(i+u, j), labels(i, j+v))


def extension(p, q, r, s, k, i, j):
    u, v = r+k*p, s+k*q
    sign = p*s-q*r
    assert abs(sign) == 1
    w = [1, 0, 0]

    def length(h):
        return (p*h-int(sign*h > 0))//q

    def row(t, size):
        for x in range(size % 3):
            w[(x-t) % 3] += 1

    for h in range(-j, v):
        row(j+h, i+u-length(h))
    h = 0
    while (size := i-length(h)) > 0:
        row(j+v+h, size)
        h += 1
    for t in (0, 1, 3):
        for x in range((i+u-length(t-j)) % 3):
            w[(x-t) % 3] -= 1
            for c in labels(x, t):
                w[c] += 1
    return mixed(w, labels(i+u, j), labels(i, j+v))


def sample(p, q, r0, s0):
    sign = p*s0-q*r0
    sigma = (p+q) % 3
    assert sigma and abs(sign) == 1
    m = next(t for t in range(6, 9) if (r0+s0+t*(p+q)) % 3 == 0)
    r, s = r0+m*p, s0+m*q
    for k in range(1, 4):
        u, v = r+k*p, s+k*q
        for i, j in [(0, 1), (0, 2), (3, 3), (0, 4), (1, 5), (p, 1),
                     (p+3, q+4), (p//2, q//2), (p-1, q)]:
            h = extension(p, q, r, s, k, i, j)
            assert h == direct(u, v, i, j)
            assert h == extension(p, q, r, s, k+3, i, j)
            assert h == extension(p, q, r, s, k, i+3*p, j)
            if j >= 4:
                assert h == extension(p, q, r, s, k, i, j+3*q)
            if (u+v) % 3 == 2:
                assert h >= 0

    if sign < 0:
        return
    k = 3-sigma
    u, v = r+k*p, s+k*q
    offsets = [(0, 1), (1, 1), (0, 2)] if sigma == 1 else [(0, 1)]
    for i0, j0 in offsets:
        i, j = i0+(sigma-1)*p, j0+q
        assert direct(u, v, i, j) == extension(p, q, r, s, k, i, j) == 1
        w = before(i0, j0, sigma)
        c = (i0-sigma-j0) % 3
        w[(c-sigma) % 3] -= 1
        w[c] += sigma-1
        assert mixed(w, ((c-sigma) % 3,), ((c+(sigma-1)*sigma) % 3,)) == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for z in [(65, 41, 19, 12), (27, 17, 19, 12),
              (19, 12, 8, 5), (84, 53, 65, 41)]:
        sample(*z)
        print("direct counts and periods agree for", z[:2])
    tail = Fraction(151, 2592)
    assert 0 < Fraction(19, 81)-tail < Fraction(19, 81)+tail < Fraction(11, 36)
    assert 0 < Fraction(535, 2592)-tail < Fraction(535, 2592)+tail < Fraction(1, 3)
    print("moving-offset lower bounds beat both table bounds")
