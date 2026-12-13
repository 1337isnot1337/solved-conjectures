"""Short integer enumerations for SIGNED.md and FRAMES.md."""
from math import isqrt


def cost(t):
    return t*(t-1)//2


def loss(s):
    return max(0, -s, s-14)


def test_site(g, k, x):
    m = k + g
    a, b = 5*m % 9, 5*m % 11
    h, remainder = divmod(11*a + 9*b - m, 99)
    assert remainder == 0 and -1 <= h <= 1
    d = cost(g) + m*h + 99*cost(h) - a*b
    assert d <= cost(g)
    y = g + h - x
    return cost(x) + cost(y) + loss(2*a - 4*x) + loss(3*y + b) <= d


def site_table():
    for g in [2, 3, 4]:
        out = []
        for k in range(50 if g == 4 else 99):
            a, b = 5*(k+g) % 9, 5*(k+g) % 11
            if g != 4 and a*b == 0:
                continue
            for x in range(-3, 5):
                if not test_site(g, k, x):
                    continue
                if g != 4 or test_site(-3, k, x-3-(a == 8)):
                    out.append((k, a, b, x))
        yield out


def norm_table(n, characteristic=False):
    for m in range(n % 2, isqrt(99*n)//7+1, 2):
        for yy in range(n + 4*m*m+1):
            zz = n + 4*m*m - yy
            if yy % 2 != m % 2 or yy % 7 != 2*m*m % 7 or zz % 7 != 2*m*m % 7:
                continue
            if yy < max(11*m, 33*m-198) or zz < max(18*m, 54*m-198):
                continue
            if characteristic:
                if yy % 8 != 99 % 8 or yy < max(99, 44*m-297) or zz < max(36*m, 108*m-792):
                    continue
            yield m, yy, zz


if __name__ == "__main__":
    cases = list(site_table())
    assert cases == [[], [(28, 2, 1, 1)], [(14, 0, 2, 0), (49, 4, 1, 2)]]
    print("Exceptional site cases", cases)
    for n in range(7, 50, 7):
        pairs = list(norm_table(n))
        expected = [(0, j, n-j) for j in range(0, n+1, 14)] if n % 2 == 0 else []
        if n == 42:
            expected.append((2, 22, 36))
        if n == 49:
            expected.extend([(1, 23, 30), (5, 57, 92)])
        assert pairs == expected
        print(n, pairs)
    odd = list(norm_table(147, characteristic=True))
    assert odd == [(1, 107, 44), (9, 99, 372), (11, 235, 396)]
    print("Odd", odd)
