"""Reproduce order-three.md with exact arithmetic and no external packages."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


F = Q(5, 8)


def cleared(x, y, label):
    n = x + y
    u, v = Q(n, x*y), Q(n+2, (x+1)*(y+1))
    a = v / u
    if label == "L":
        val = (v + Q(1, y*(y+1))) * (1 - F*v) - a*v
        return 8*y*(x+1)**2*n*(y+1)**2 * val
    if label == "U":
        val = a - (1-u) * Q(n-1, n-2)
        return x*y*(x+1)*n*(y+1)*(n-2) * val
    assert label == "D"
    up, vp = Q(n, (x+1)*(y-1)), Q(n+2, (x+2)*y)
    ap = vp / up
    val = 4 * (ap*(1+F*u)*(1+F*up) - 1 - Q(2, n-2))
    val -= (ap/a - 1) * x*(x+1)*u * Q(n-1, n-2)
    return 16*x*y**3*(x+2)*n*(n-2) * val


def interpolate(values):
    """Monomial coefficients from values at 1,2,... by Newton interpolation."""
    out = [Q(0)] * len(values)
    basis = [Q(1)]
    for j in range(1, len(out) + 1):
        for i, b in enumerate(basis):
            out[i] += b * values[0]
        values = [y - x for x, y in zip(values, values[1:])]
        # Multiply by (X-j)/j.
        basis = [(x - j*y)/j for x, y in zip([Q(0)] + basis, basis + [Q(0)])]
    return out


def check_table():
    cones = [
        ("L", lambda k, l: (1+k, 2+2*k+l), 4, 15, 3),
        ("L", lambda k, l: (1+k+l, 1+2*k+l), 4, 15, 8),
        ("U", lambda k, l: (1+k, 1+k+l), 5, 19, 1),
        ("D", lambda k, l: (3+k, 5+k+l), 6, 25, 16),
    ]
    for label, xy, deg, count, least in cones:
        grid = range(1, deg + 2)
        rows = [interpolate([cleared(*xy(k, l), label) for l in grid])
                for k in grid]
        coeffs = {(i, j): z for j, col in enumerate(zip(*rows))
                  for i, z in enumerate(interpolate(list(col))) if z}
        assert max(i+j for i, j in coeffs) == deg
        assert len(coeffs) == count and min(coeffs.values()) == least
        assert all(v.denominator == 1 for v in coeffs.values())
        for k, l in [(11, 17), (18, 0), (0, 8)]:
            assert sum(z*k**i*l**j for (i, j), z in coeffs.items()) == cleared(
                *xy(k, l), label)
        print(label, "degree", deg, "terms", count, "minimum", least)

    for x in range(1, 7):
        # sqrt((x+2)/f) < 2 + sqrt(x/2)
        rem = (x+2) / F - 4 - Q(x, 2)
        assert rem <= 0 or rem**2 < 8*x
    assert Q(7**2 * 8**2, 9**3) > 1/F**3


def check_values(m=18):
    # Inclusion-exclusion counts calculated independently of the recurrence.
    ij = range(1, m+1)
    a = {(x, y): sum((-1)**k * comb(x+y, k) * (y-k)**(x+y-1)
                     for k in range(y)) for x in ij for y in ij}
    k = {xy: value / Q(factorial(sum(xy))) for xy, value in a.items()}
    small = range(1, m)
    c = {(x, y): 1 - k[x+1, y]*k[x, y+1] / (k[x, y]*k[x+1, y+1])
         for x in small for y in small}
    assert c[1, 1] == Q(2, 3)
    for (x, y), value in c.items():
        u = Q(1, x) + Q(1, y)
        v = Q(1, x+1) + Q(1, y+1)
        assert F*v <= value <= u and 0 < value < 1
        if x + y > 2:
            p = Q(y*a.get((x-1, y), 0), a[x, y])
            t = p*c.get((x-1, y), 0) + (1-p)*c.get((x, y-1), 0)
            assert value == t / (v/u + t)
            if x <= y:
                assert p <= Q(x-1, x+y-2)
        if y >= x + 2:
            assert 0 <= value - c[x+1, y-1] <= Q(4, x*(x+1))

    # Direct check of every third-order minor in a smaller block.
    triples = list(combinations(range(1, 12), 3))
    for i, j, h in triples:
        for r, s, t in triples:
            assert (a[i, r] * (a[j, s]*a[h, t] - a[j, t]*a[h, s])
                    - a[i, s] * (a[j, r]*a[h, t] - a[j, t]*a[h, r])
                    + a[i, t] * (a[j, r]*a[h, s] - a[j, s]*a[h, r])) > 0
    print(len(c), "adjacent ratios and", len(triples)**2, "order-three minors passed")


if __name__ == "__main__":
    check_table()
    check_values()
