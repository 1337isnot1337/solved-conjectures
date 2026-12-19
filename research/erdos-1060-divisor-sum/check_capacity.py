"""Rational checks for CAPACITY.md. Run with Python 3 and assertions enabled."""
from fractions import Fraction as Q
from math import factorial

t, b, h = Q("0.7"), Q("0.08445"), Q("0.59")
c, C = Q("0.18"), Q("0.32")
credit = {2: Q("0.31"), 4: Q("0.64")}
g = {2: [Q("0.58"), Q(0)], 4: [Q("0.83"), Q("0.539"), Q("0.248"), Q(0)]}


def exp_lo(x):
    assert 0 <= x <= 1
    return sum(x**j / factorial(j) for j in range(13))


def exp_hi(x):
    return exp_lo(x) + 2 * x**13 / factorial(13)


def rows(d):
    f = g[d]
    assert all(x - y >= y - z >= 0 for x, y, z in zip(f, f[1:], f[2:]))
    assert c * h * 7 >= credit[d] and C * (d - 1) >= credit[d]
    minimum = 1
    for k in range(d):
        a = f[k:]
        for j in range(7):
            slope = a[0] - a[min(1, len(a)-1)]
            x = 0 if not slope else min(h, max(0, (1 + a[0]) / slope - c / slope**2))
            y = a[0] - x * slope
            minimum = min(minimum, y + y*y/2 + c*(j*h+x) + C*k)
            a = [(1-h)*u + h*v for u, v in zip(a, a[1:] + [Q(0)])]
    assert minimum >= credit[d]
    print("row", d, "minimum", minimum)


def columns():
    for d in range(2, 6):
        # A pair records the positive exponents on a chain and its mass.
        law = [((1,), t - (t**3 if d >= 3 else 0) - (t**5 if d == 5 else 0)),
               ((2,), t*t)]
        if d >= 3:
            law.append(((1, 3), t**3))
        if d >= 4:
            law.append(((4,), t**4))
        if d == 5:
            law.append(((1, 5), t**5))
        z = sum(m for _, m in law)
        assert z >= 1 and all(m > 0 for _, m in law)
        for e in range(1, d+1):
            assert sum(m for chain, m in law if e in chain) == t**e
        degree = {2: 1, 3: 2, 4: 2, 5: 4, 6: 2}
        mu = 0
        for order in range(2, d+2):
            p = sum(m for chain, m in law if (chain[-1]+1) % order == 0) / z
            assert p <= h
            mu += p * degree[order]
        assert mu == sum(chain[-1]*m for chain, m in law) / z
        if d in g:
            for j, floor in enumerate(g[d]):
                assert sum(m for chain, m in law if chain[-1]+j < d) >= floor*z
        price = b*d if d < 5 else Q("0.404")
        assert z <= exp_lo(price + (credit.get(d, 0) - c*mu)/11)
        print("column", d, "mass", z, "mean", mu)
    u = Q("0.726")
    assert t*exp_hi(C*Q("1.212")/11) < u
    assert exp_hi(Q("0.404")) + u**6 < exp_lo(6*b)
    assert u**7 < b*exp_lo(6*b)
    s = Q("0.652")
    assert t**6 < s**5
    assert b-C*Q("1.01")/11 > Q("0.055")
    for d in (2, 4, 6):
        z = s+s*s+(s**4 if d >= 4 else 0)+(s**6 if d >= 6 else 0)
        assert z <= exp_lo(Q("0.066")*d)
    assert s**7 < Q("0.066")
    assert t*exp_lo(2*(Q("0.2628")-b)) > 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in (2, 4):
        rows(d)
    columns()
    print("All rational bounds passed.")
