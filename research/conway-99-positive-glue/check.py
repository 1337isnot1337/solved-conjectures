"""Exact low-degree modular and spherical calculations for the positive lattice."""
from fractions import Fraction as Q
from itertools import product

# The positive coset j has index d = 11 (x,x)/2 congruent to -j^2.
COS = {-j * j % 11: j for j in range(6)}
INDICES = [d for d in range(34) if d % 11 in COS]
OLD = [0, 11, 17, 18, 19, 21, 22]
NEW = [24, 28, 29, 30, 32, 33]


def convolution(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(4)]


def power(a, n):
    result = [1, 0, 0, 0]
    for _ in range(n):
        result = convolution(result, a)
    return result


def relation(weight):
    """Linear functional on q^0,...,q^3 killing the three modular basis forms."""
    e4 = [1, 240, 2160, 6720]
    e6 = [1, -504, -16632, -122976]
    delta = [0, 1, -24, 252]
    b = weight % 4 // 2
    row = [0, 0, 0, 1]
    for i in (2, 1, 0):
        a, rem = divmod(weight - 12 * i - 6 * b, 4)
        assert not rem and a >= 0
        form = convolution(power(delta, i), convolution(power(e4, a), power(e6, b)))
        assert form[:i + 1] == [0] * i + [1]
        row[i] = -sum(x * y for x, y in zip(row, form))
    return row


def binary_points(j):
    """Points (p/sqrt(2), q/sqrt(22)) of K + j k with index through 33."""
    for p in range(-3, 4):
        for q in range(-11, 12):
            if (q - 2 * j - 11 * p) % 22:
                continue
            e, rem = divmod(11 * p * p + q * q, 4)
            assert not rem and e % 11 == j * j % 11
            if e <= 33:
                yield e, p, q


def equation(l, m):
    """A harmonic in the auxiliary plane of degree l, with m radial powers."""
    row = relation(28 + l + 2 * m)
    c = [Q(1)]
    for k in range(m):
        c.append(-c[-1] * Q((m - k) * (m - k + l), (k + 1) * (27 + k)))
    result = {}
    for d in INDICES:
        j = COS[d % 11]
        value = 0
        for e, p, q in binary_points(j):
            if d + e > 33:
                continue
            i, rem = divmod(d + e, 11)
            assert not rem
            angular = 1 if l == 0 else q * q - 11 * p * p
            radial = sum(t * d**k * e**(m - k) for k, t in enumerate(c))
            value += row[i] * angular * radial
        result[d] = (2 if j else 1) * value
    return result


def control():
    """All cosets for E8^6 plus D5 extended by (1,1,1,1,1,sqrt(11))/2."""
    counts = dict.fromkeys(INDICES, 0)
    e8six = power([1, 240, 2160, 6720], 6)
    # In coset j shift the last coordinate by 8j/sqrt(11).
    for j in range(6):
        for last in range(-16, 17):
            s, rem = divmod(last - 16 * j, 11)
            if rem:
                continue
            choices = [u for u in range(-4, 5) if (u - s) % 2 == 0]
            for first in product(choices, repeat=5):
                if (sum(first) - 5 * s) % 4:
                    continue
                d, rem = divmod(11 * sum(u * u for u in first) + last * last, 8)
                assert not rem and d % 11 == -j * j % 11
                for i, size in enumerate(e8six):
                    if d + 11 * i <= 33:
                        counts[d + 11 * i] += size
    assert counts[0] == 1 and counts[11] == 6 * 240 + 40
    return counts


def check_forms():
    allowed = []
    for d in INDICES:
        j = COS[d % 11]
        a = (2 * j + 5) % 11 - 5
        t, rem = divmod(14 * d + 9 * a * a, 11)
        assert not rem
        if t >= 9 * abs(a) and (abs(a), t) != (1, 11):
            allowed.append(d)
    assert allowed == OLD + NEW
    actual = control()
    rows = []
    for l, m in [(0, i) for i in range(4)] + [(2, 0), (2, 1)]:
        eq = equation(l, m)
        assert sum(eq[d] * actual[d] for d in INDICES) == 0
        rows.append([eq[d] for d in NEW] + [-eq[d] for d in OLD])
    for i in range(6):
        j = next(k for k in range(i, 6) if rows[k][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [Q(x) / rows[i][i] for x in rows[i]]
        for k, row in enumerate(rows):
            if i != k:
                rows[k] = [x - row[i] * y for x, y in zip(row, rows[i])]
    assert rows[0][6:] == [1693, 57, 3, 5, -1, -3, 1]
    assert rows[5][6:] == [6739456, 52992, 4290, 2288, 1100, 198, -8]
    print("All six equations pass the determinant-11 control.")
    print("Columns", OLD)
    for d, row in zip(NEW, rows):
        assert all(v.denominator == 1 for v in row)
        print(d, *map(int, row[6:]))


def polynomial(n, scale, terms, t):
    """Constant coefficient 1 and positive higher Gegenbauer coefficients."""
    g = [Q(1), t]
    for k in range(2, max(terms) + 1):
        g.append(((2 * k + n - 4) * t * g[-1] - (k - 1) * g[-2]) / (k + n - 3))
    return 1 + sum(Q(v, scale) * g[k] for k, v in terms.items())


def check_spheres():
    def first(t):
        return polynomial(54, 2017237, {2: 10529987, 6: 9215820306, 10: 624303486180}, t)

    def second(t):
        return polynomial(53, 61334457, {4: 23045369438, 8: 2749262420905}, t)

    assert all(first(Q(i, 4)) == 0 for i in range(-2, 3))
    assert all(second(Q(i, 7)) == 0 for i in (-3, -1, 1, 3))
    assert 628118 < 2 * first(Q(1)) < 628119
    assert 0 < 2 * first(Q(3, 4)) < 17382
    assert 0 < 2 * second(Q(1)) < 90402
    assert 0 < second(Q(5, 7)) < 1758
    assert 5528 * 628118 > 17382 * 90402 and 5528**2 > 17382 * 1758
    assert 1693 - 3 * 99 == 1396
    assert 6739456 + 198 * 99 - 8 * 628118 == 1734114
    assert 52992 - 8 * 5528 == 8768
    assert 1734114 - 48 * 99 == 1729362
    print("Both spherical bounds pass. Lower bound 1734114 + 8768 R.")


if __name__ == "__main__":
    check_forms()
    check_spheres()
