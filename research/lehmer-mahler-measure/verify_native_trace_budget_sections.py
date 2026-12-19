"""Exact lattice counts for the native ellipse-budget simplex and its faces."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def allocations(total, slots):
    if slots == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in allocations(total - x, slots - 1):
            yield (x,) + rest


def differences(values):
    while len(values) > 1:
        values = [b - a for a, b in zip(values, values[1:])]
    return values[0]


def rational_sections(weights, log_radii, denominator, levels):
    """Recover each volume from the top finite difference of actual grid counts."""
    m = len(weights)
    mass = [w * a for w, a in zip(weights, log_radii)]
    support = sum(a > 0 for a in mass)
    computed = 0
    for j in range(1, m + 1):
        counts = [[] for _ in levels]
        totals = []
        for dilation in range(1, j + 1):
            n = denominator * dilation
            assert all((n * a).denominator == 1 for a in mass)
            thresholds = [[int(l * n * a) for a in mass] for l in levels]
            hits = [0] * len(levels)
            size = 0
            for face in combinations(range(m), j):
                for x in allocations(n, j):
                    full = [0] * m
                    for i, value in zip(face, x):
                        full[i] = value
                    size += 1
                    for z, required in enumerate(thresholds):
                        hits[z] += all(y >= a for y, a in zip(full, required))
            assert size == comb(m, j) * comb(n + j - 1, j - 1)
            totals.append(size)
            for z, l in enumerate(levels):
                counts[z].append(hits[z])
                free = n - sum(thresholds[z])
                faces = comb(m - support, j - support) if j >= support else 0
                expected = faces * comb(free + j - 1, j - 1) if free >= 0 else 0
                assert hits[z] == expected
        for l, hits in zip(levels, counts):
            faces = comb(m - support, j - support) if j >= support else 0
            slack = 1 - l * sum(mass)
            section = int(slack >= 0) if j == 1 else max(slack, 0) ** (j - 1)
            assert F(differences(hits), differences(totals)) == F(faces, comb(m, j)) * section
            computed += 1
    return computed


def polyval(coeffs, x):
    s = 0
    for a in reversed(coeffs):
        s = s * x + a
    return s


def isolate(coeffs, a, b):
    a, b = F(a), F(b)
    assert polyval(coeffs, a) * polyval(coeffs, b) < 0
    for _ in range(50):
        mid = (a + b) / 2
        if polyval(coeffs, a) * polyval(coeffs, mid) < 0:
            b = mid
        else:
            a = mid
    return a, b


def interval_eval(coeffs, interval):
    lo = hi = F(0)
    for a in reversed(coeffs):
        products = [s * x for s in (lo, hi) for x in interval]
        lo, hi = a + min(products), a + max(products)
    return lo, hi


def absolute(interval):
    lo, hi = interval
    return (F(0) if lo <= 0 <= hi else min(abs(lo), abs(hi)), max(abs(lo), abs(hi)))


def at_most(interval, cutoff):
    lo, hi = interval
    if hi <= cutoff:
        return True
    assert lo > cutoff, (interval, cutoff)
    return False


def chebyshev(n, x):
    a, b = 2, x
    for _ in range(n):
        a, b = b, x * b - a
    return a


def fits_ticks(interval, ticks, n):
    if at_most(interval, 2):
        return True
    lo, hi = interval
    bound = F(2) ** ticks + F(2) ** -ticks
    return at_most((chebyshev(n, lo), chebyshev(n, hi)), bound)


def integer_rows(roots, ranges):
    rows = {}
    for coeffs in product(*ranges):
        row = tuple(absolute(interval_eval(coeffs, v)) for v in roots)
        if all(at_most(v, F(5, 2)) for v in row):
            rows[coeffs] = row
    return rows


def cubic_native_simplex():
    # t^3-4t-1 has no rational root. Its prime discriminant 229 makes
    # 1,t,t^2 an integral basis. For |y_i|<=5/2, interpolate y(X) from
    # sum_i y_i (X^2+t_i X+t_i^2-4)/(3t_i^2-4). At the three isolated
    # roots |3t_i^2-4|>3, |t_i|<3, |t_i^2-4|<5, giving the ranges below.
    p = (-1, -4, 0, 1)
    assert -4 * (-4) ** 3 - 27 == 229
    assert all(229 % k for k in range(2, 16))
    assert all(polyval(p, a) != 0 for a in (-1, 1))
    roots = [isolate(p, -2, -1), isolate(p, -1, 0), isolate(p, 2, 3)]
    for root in roots:
        assert absolute(interval_eval((-4, 0, 3), root))[0] > 3
        assert absolute(root)[1] < 3
        assert absolute(interval_eval((-4, 0, 1), root))[1] < 5
    rows = integer_rows(roots, [range(-13, 14), range(-8, 9), range(-3, 4)])
    compact = {(k, 0, 0) for k in range(-2, 3)}
    first = {(0, -1, 0), (0, 1, 0)}
    second = {(-2, 0, 1), (2, 0, -1)}
    assert set(rows) == compact | first | second
    assert all(at_most(rows[y][j], 2) for y in first | second for j in range(2))
    t = roots[2]
    assert at_most((chebyshev(2, t[0]), chebyshev(2, t[1])), F(5, 2))
    assert not at_most((chebyshev(3, t[0]), chebyshev(3, t[1])), F(5, 2))

    # At T=log 2 an allocation (x_1,...,x_m)/n gives allowed radii
    # 2^(x_i/n). Compare by monotonic Chebyshev powers, using no logs.
    boxes = 0
    for n in (5, 9, 17):
        grid = {y: [[fits_ticks(v, k, n) for k in range(n + 1)] for v in row]
                for y, row in rows.items()}
        thresholds = [next((k for k in range(n + 1) if fits_ticks(t, k, l * n)), n + 1)
                      for l in (1, 2, 3)]
        for j in range(1, 4):
            for face in combinations(range(3), j):
                counts = Counter()
                for x in allocations(n, j):
                    ticks = dict(zip(face, x))
                    visible = {y for y, table in grid.items()
                               if all(table[i][ticks.get(i, 0)] for i in range(3))}
                    assert compact <= visible
                    actual = len(visible - compact) // 2
                    assert actual == sum(ticks.get(2, 0) >= q for q in thresholds)
                    counts[actual] += 1
                    boxes += 1
                for l, q in enumerate(thresholds, 1):
                    target = comb(n - q + j - 1, j - 1) if 2 in face and n >= q else 0
                    assert sum(v for k, v in counts.items() if k >= l) == target
    return boxes


def quadratic_two_lines():
    # In Q(sqrt(13)), t^2=t+3 has prime discriminant 13. If both real
    # conjugates of a+bt have modulus <=5/2, |b|<=5/sqrt(13)<2 and
    # |2a+b|<=5. The two conjugate trace pairs expand at different places.
    p = (-3, -1, 1)
    assert 1 + 4 * 3 == 13
    roots = [isolate(p, -2, -1), isolate(p, 2, 3)]
    rows = integer_rows(roots, [range(-3, 4), range(-1, 2)])
    active = {y: tuple(i for i, v in enumerate(row) if not at_most(v, 2))
              for y, row in rows.items()}
    assert {y for y, supp in active.items() if supp == (0,)} == {(1, -1), (-1, 1)}
    assert {y for y, supp in active.items() if supp == (1,)} == {(0, 1), (0, -1)}
    assert all(len(supp) <= 1 for supp in active.values())
    # The two lines cannot overlap at T=log 2 since lambda^2>2.
    t = roots[1]
    assert not at_most((chebyshev(2, t[0]), chebyshev(2, t[1])), F(5, 2))
    # Keep the first place compact and increase only the second radius to 4.
    # |b| <= (17/4+2)/sqrt(13) < 2, and |2a+b| <= 25/4.
    marked = set()
    for a, b in product(range(-4, 5), range(-1, 2)):
        small, large = [absolute(interval_eval((a, b), root)) for root in roots]
        if at_most(small, 2) and not at_most(large, 2) and at_most(large, F(17, 4)):
            marked.add((a, b))
    assert marked == {(0, 1), (0, -1), (1, 1), (-1, -1)}
    assert at_most((chebyshev(2, t[0]), chebyshev(2, t[1])), F(17, 4))
    assert not at_most((chebyshev(3, t[0]), chebyshev(3, t[1])), F(17, 4))
    return sum(bool(supp) for supp in active.values())


def gaussian_endpoint():
    # In Z[i] at its sole complex place, T=log Z means radius sqrt(Z).
    # The squared semiaxes are (Z+1)^2/Z and (Z-1)^2/Z respectively.
    def rows(z):
        return {(a, b) for a, b in product(range(-3, 4), repeat=2)
                if F(a*a)*z/(z+1)**2 + F(b*b)*z/(z-1)**2 <= 1}
    compact = {(a, 0) for a in range(-2, 3)}
    first = {(0, -1), (0, 1)}
    for z in (F(5, 2), F(8, 3)):
        assert (z + 1)**2 / z < 9 and (z - 1)**2 / z < 4
    assert rows(F(5, 2)) == compact
    assert rows(F(8, 3)) == compact | first
    # At T=2 log(phi) the semiaxes are sqrt(5),1. The unit i*phi
    # and its inverse have trace i, attaining the first level on the
    # zero-dimensional simplex.
    exact = {(a, b) for a, b in product(range(-3, 4), repeat=2) if a*a + 5*b*b <= 5}
    assert exact == compact | first
    return len(exact)


if __name__ == "__main__":
    laws = rational_sections((1, 2, 1, 2), (F(1, 8), F(1, 8), 0, 0), 8, (1, 2, 3))
    laws += rational_sections((2, 1, 1), (F(1, 6), F(1, 6), 0), 6, (1, 2, 3))
    laws += rational_sections((1, 2, 1), (0, F(1, 4), 0), 4, (1, 2, 3))
    print("Rational face-volume and level identities:", laws)
    print("Cubic native budget boxes:", cubic_native_simplex())
    print("Quadratic noncompact traces on two different lines:", quadratic_two_lines())
    print("Gaussian integers on or inside the exact endpoint ellipse:", gaussian_endpoint())
