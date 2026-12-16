"""Exact integer checks for the two directed walk arguments in REGULAR-WALKS.md."""

from functools import cache
from math import comb

# Represent a weighted event generating polynomial by (f(z), z f'(z)).
# Each component is rounded outwards in units of 10^(-120).
SCALE = 10**120
ZERO = (0, 0)
ONE = (SCALE, 0)


def div(a, b, up):
    return (a + int(up) * (b - 1)) // b


def zvalue(inv, up=True):
    return (div((inv + 1) * SCALE, inv, up),) * 2


def total(terms, den=1, up=True):
    x = y = 0
    for c, (a, b) in terms:
        assert c >= 0 and a >= 0 and b >= 0
        x += c * a
        y += c * b
    return div(x, den, up), div(y, den, up)


def times(*pairs, up=True):
    x, y = ONE
    for a, b in pairs:
        x, y = div(x * a, SCALE, up), div(x * b + y * a, SCALE, up)
    return x, y


def powers(p, n, up=True):
    result = [ONE]
    for _ in range(n):
        result.append(times(result[-1], p, up=up))
    return result


@cache
def counts(n, s):
    # k unresolved children use uniform omitted labels, n-k others singletons.
    # j children threaten both parent colours and r threaten neither.
    return [
        sum(
            comb(k, j)
            * comb(n - k, r)
            * sum(
                comb(n - j - r, t)
                for t in range(max(0, n - s - j), min(n - j - r, s - r) + 1)
            )
            for j in range(k + 1)
            for r in range(n - k + 1)
        )
        for k in range(n + 1)
    ]


def root(n, s, u, d, z):
    a = counts(n, s)
    return total(
        ((comb(n, i) * a[i], times(z, u[i], d[n - i])) for i in range(n + 1)), 3**n
    )


def adaptive(k, g, first, last, inv):
    s = k // 2
    depths = [min(i, g - 1 - i) for i in range(first, last + 1)]
    assert min(depths) > 0
    assert (
        max(
            abs(i - j) + a + b
            for i, a in enumerate(depths)
            for j, b in enumerate(depths)
        )
        < g
    )
    z = zvalue(inv)
    u = [powers(z, k)]
    d = [powers(ZERO, k)]
    a = [powers(ZERO, k)]
    off = [None]
    b = counts(k, s)
    for t in range(1, max(depths) + 1):
        off.append(root(k - 1, s, u[t - 1], d[t - 1], z))
        ut = root(k, s, u[t - 1], d[t - 1], z)
        if t == 1:
            at = total(
                (
                    (
                        2 * comb(j - 1, s) * 2 ** (j - 1 - s) * 3 ** (k - j),
                        times(z, u[0][j]),
                    )
                    for j in range(s + 1, k + 1)
                ),
                3**k,
            )
        else:
            at = total(
                (
                    (
                        comb(i, j) * comb(k - i - 1, h) * (b[j + h + 1] - b[j + h]),
                        times(
                            z,
                            a[t - 1][1],
                            u[t - 1][j],
                            d[t - 1][i - j],
                            u[t - 2][h],
                            d[t - 2][k - i - 1 - h],
                        ),
                    )
                    for i in range(k)
                    for j in range(i + 1)
                    for h in range(k - i)
                ),
                3**k,
            )
        dt = total([(1, at), (1, d[-1][1])])
        a.append(powers(at, k))
        u.append(powers(ut, k))
        d.append(powers(dt, k))
    tail = u[depths[-1]][1]
    f = times(tail, *(off[t] for t in depths[:-1]))
    n = last - first
    rate = total([(k**n, f)], 3**n * (n + 1))[1]
    return (inv + 1) * rate


# k, required girth, first and last indices of the depth profile, inverse tilt.
WALKS = [
    (3, 11, 1, 7, 100),
    (5, 13, 2, 8, 1500),
    (7, 14, 3, 9, 10**4),
    (9, 14, 3, 9, 4 * 10**4),
    (11, 14, 3, 8, 66_666),
    (13, 15, 4, 9, 4 * 10**5),
    (15, 15, 4, 9, 666_666),
    (17, 16, 5, 10, 7 * 10**6),
    (19, 16, 5, 9, 12 * 10**6),
    (21, 17, 5, 10, 66_666_666),
    (23, 19, 6, 11, 2 * 10**9),
    (25, 20, 7, 12, 2 * 10**10),
    (27, 22, 7, 13, 7 * 10**11),
    (29, 25, 9, 15, 7 * 10**13),
    (31, 29, 11, 17, 2 * 10**16),
]


@cache
def primary(k):
    s = k // 2
    p = [0] * (k + 2)
    g = [0] * (k + 2)
    for a in range(k + 1):
        r = max(0, s + 1 - a)
        p[r] += comb(k, a) * 2 ** (k - a) * comb(k - a, r) * 2 ** (k + 1 - r)
        for b in range(k - a + 1):
            t = max(0, s + 1 - b)
            g[r + t] += (
                comb(k, a)
                * comb(k - a, b)
                * comb(k - a, r)
                * comb(k - b, t)
                * 2 ** (k + 1 - r - t)
            )
    return p, g, 3**k * 2 ** (k + 1)


def witness(k, h, inv):
    p, g, den = primary(k)

    def tree(up):
        z = zvalue(inv, up)
        zpower = powers(z, k, up)[k]
        t = ZERO

        def apply(coeff, t):
            return times(
                zpower, total(zip(coeff, powers(t, k + 1, up)), den, up), up=up
            )

        for _ in range(h):
            t = apply(p, t)
        if not up:
            return t
        return total([(1, apply(p, t)), (1, apply(g, t))])

    upper = tree(True)
    lower = tree(False)
    diff = tuple(a - b for a, b in zip(upper, lower))
    assert min(diff) >= 0
    return (inv + 1) * times(zvalue(inv), diff)[1]


# First odd degree, last odd degree, promotion rounds, inverse tilt.
PROMOTIONS = [
    (33, 33, 13, 500),
    (35, 35, 9, 500),
    (37, 37, 8, 500),
    (39, 39, 7, 500),
    (41, 41, 6, 400),
    (43, 45, 5, 400),
    (47, 53, 4, 300),
    (55, 63, 3, 300),
    (65, 85, 2, 200),
    (87, 147, 1, 200),
]


def check():
    covered = {}
    for args in WALKS:
        k, g = args[:2]
        v = adaptive(*args)
        print("adaptive", k, "girth", g, "bound", v / SCALE, flush=True)
        assert v < SCALE
        covered[k] = g
    for lo, hi, h, inv in PROMOTIONS:
        for k in range(lo, hi + 1, 2):
            v = witness(k, h, inv)
            print("witness", k, "girth", 2 * h + 3, "bound", v / SCALE, flush=True)
            assert v < SCALE
            covered[k] = 2 * h + 3
    assert sorted(covered) == list(range(3, 148, 2))
    assert 6 * 150**2 * comb(149, 75) * 2**74 < 3**149
    assert 8 * 152**2 < 9 * 150**2
    print("PASS, maximum required girth", max(covered.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
