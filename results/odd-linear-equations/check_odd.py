"""Exact small slice tests for odd linear equations. Standard library only.

Compute EVERY even-subset integral by endpoint convolution, without
discarding any assignment based on which face it meets. Compare with
the moment and corner formulas in PROOF.md.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, lcm, prod


def require(test, info):
    if not test:
        raise ArithmeticError(info)


def profile(a, c):
    """z = c/M. Return integer endpoint data for C times H."""
    k = len(a)
    m = -Q(sum(x * y for x, y in zip(a[:-1], c)), a[-1])
    require(m > max(c) and min(c) > 0 and len(c) == k - 1, (a, c, m))
    b = [Q(x, a[-1]) for x in a[:-1]]
    eta = min(map(abs, b)) / k
    rho = 1 / (10**5 * m)
    z = [x / m for x in c]
    z[0] -= rho * (sum(map(abs, b)) - eta) / b[0]
    for i, x in enumerate(z):
        require(rho < x < 1 - rho, x)
        for y in z[:i]:
            require(abs(x - y) > 2 * rho, (x, y))

    jumps = {}
    for i, x in enumerate(z):
        last = 0
        for j in range(k + 1):
            now = (-1) ** (j + (i == 0)) * comb(k - 1, j)
            jumps[x - rho + 2 * rho * j / k] = now - last
            last = now
        require(last == 0, last)
    den = lcm(*(x.denominator for x in jumps))
    grid = {int(x * den): y for x, y in jumps.items()}
    for p in range(k):
        require(sum(x**p * y for x, y in grid.items()) == 0, (a, p))
    return den, grid, rho, eta, b


def histogram(rows):
    """Signed histogram of sums of chosen endpoints times coefficients."""
    out = {0: 1}
    for a, endpoints in rows:
        nxt = {}
        for x, h in endpoints.items():
            offset = a * x
            for u, count in out.items():
                v = u + offset
                nxt[v] = nxt.get(v, 0) + h * count
        out = {v: h for v, h in nxt.items() if h}
    return out


def convolution(rows):
    """Sum the signed (k-1)st power of the negative part of the total.

    Split the endpoints in two groups. For a first-group sum u, expand
    (-u-v)^(k-1) against prefix moments of the second group up to v < -u.
    """
    d = len(rows) - 1
    left = histogram(rows[::2])
    right = iter(sorted(histogram(rows[1::2]).items()))
    entry = next(right, None)
    moments = [0] * (d + 1)
    total = 0
    for u in sorted(left, reverse=True):
        while entry and entry[0] < -u:
            v, count = entry
            for j in range(d + 1):
                moments[j] += count * (-v) ** j
            entry = next(right, None)
        total += left[u] * sum(
            comb(d, j) * (-u) ** (d - j) * moments[j] for j in range(d + 1)
        )
    return total


def check(a, c):
    k = len(a)
    den, jumps, rho, eta, b = profile(a, c)
    unit = {0: 1, den: -1}
    base = prod(a) * factorial(k - 1) * den ** (k - 1)
    central = comb(k - 1, (k - 1) // 2)
    mass = Q(convolution([(v, unit) for v in a]), base)
    require(mass > 0, mass)
    cap = (rho * eta / central) ** (k - 1) / (factorial(k - 1) * prod(map(abs, b)))
    cache = {}
    tested = 0
    survivors = 0
    top = 0
    for mask in range(1, 1 << k):
        marked = [i for i in range(k) if mask & (1 << i)]
        d = len(marked)
        if d % 2:
            continue
        key = tuple(sorted((v, i in marked) for i, v in enumerate(a)))
        if key not in cache:
            rows = [(v, jumps if yes else unit) for v, yes in key]
            rows.sort(key=lambda row: len(row[1]), reverse=True)
            cache[key] = Q(convolution(rows), base * central**d)
        got = cache[key]
        expected = 0
        if d == k - 1:
            m, = set(range(k)) - set(marked)
            orders = sum(
                [Q(a[i], a[m]) for i in perm] == b
                for perm in permutations(marked)
            )
            expected = -cap * orders / abs(a[m])
            survivors += orders
            top += got
        require(got == expected, (a, mask, got, expected))
        tested += 1
    kappa = -top / mass
    require(0 < kappa <= 1 and survivors > 0, (a, kappa))
    print(a, "subsets", tested, "compatible assignments", survivors, "kappa", kappa)
    return Counter(subsets=tested, compatible=survivors, equations=1)


if __name__ == "__main__":
    counts = Counter()
    for coefficients, centers in [
        ((1, 1, 1, -1, -1), (109, 167, 233, 89)),
        ((2, -2, 3, -1, 1), (101, 300, 46, 287)),
        ((1, 2, 3, -5, -1), (109, 167, 233, 89)),
        ((2, 3, 4, -25, 1), (109, 167, 233, 179)),
        ((1, 1, 1, 1, -1, -1, -1), (134, 302, 530, 789, 95, 211)),
    ]:
        counts.update(check(coefficients, centers))
    print("Verified", dict(counts))
