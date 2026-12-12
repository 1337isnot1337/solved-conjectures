"""Exact finite checks for the interval profile theorem and its progression application.

Run with python3 -I -B -O check_templates.py.  Only the standard library is used.
The nilsequence estimates and the existence of the limiting profiles are proved
in the accompanying text.  This program checks examples of the arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def require(ok, *case):
    if not ok:
        raise ArithmeticError(case)


def clip(poly, a, b, c):
    """Intersect a convex polygon with a*x + b*y <= c."""
    out = []
    for (x, y), (u, v) in zip(poly, poly[1:] + poly[:1]):
        h, k = a * x + b * y - c, a * u + b * v - c
        if h <= 0:
            out.append((x, y))
        if h * k < 0:
            t = F(h, h - k)
            out.append((x + t * (u - x), y + t * (v - y)))
    return out


def area(poly):
    return F(abs(sum(x * v - y * u
                     for (x, y), (u, v) in zip(poly, poly[1:] + poly[:1]))), 2)


def polygon_counts(forms, rows):
    # All the examples below constrain x and y themselves to (0,1].
    q, size = len(rows), len(rows[0])
    ans = defaultdict(F)
    cells = 0

    def descend(poly, indices):
        nonlocal cells
        if not area(poly):
            return
        if len(indices) == len(forms):
            cells += 1
            mass = area(poly) / (q * q)
            for x, y in product(range(q), repeat=2):
                word = ''.join(rows[(a * x + b * y) % q][j]
                               for (a, b), j in zip(forms, indices))
                ans[word] += mass
            return
        a, b = forms[len(indices)]
        for j in range(size):
            p = clip(poly, a * size, b * size, j + 1)
            p = clip(p, -a * size, -b * size, -j)
            descend(p, indices + [j])

    descend([(0, 0), (1, 0), (1, 1), (0, 1)], [])
    return ans, cells


def interval_counts(forms, rows, n):
    color = [''] + [rows[i % len(rows)][(len(rows[0]) * i - 1) // n]
                    for i in range(1, n + 1)]
    counts = Counter()
    for x, y in product(range(1, n + 1), repeat=2):
        args = [a * x + b * y for a, b in forms]
        if min(args) > 0 and max(args) <= n:
            counts[''.join(color[t] for t in args)] += 1
    return counts


def check_integrals():
    schur = [(1, 0), (0, 1), (1, 1)]
    ap = [(1, 0), (0, 1), (-1, 2)]
    examples = [
        (schur, ['00001111110'], 11, F(1, 2), F(1, 11)),
        (schur, ['0', '1'], 2, F(1, 2), F(1, 8)),
        (ap, ['0', '1'], 4, F(1, 2), F(1, 4)),
        (ap, ['0010', '1011', '0110'], 24, F(1, 2), None),
        ([(1, 0), (0, 1), (1, 0), (0, 2), (0, 1)],
         ['001', '101', '110'], 18, F(1, 2), None),
        ([(1, 0), (0, 1), (2, 0), (3, 0), (0, 2)],
         ['10', '00', '01', '11'], 48, F(1, 6), None),
    ]
    cells = comparisons = 0
    for forms, rows, h, vol, expected in examples:
        limit, size = polygon_counts(forms, rows)
        cells += size
        require(sum(limit.values()) == vol, rows, limit)
        mono = sum(v for w, v in limit.items() if len(set(w)) == 1)
        if expected is not None:
            require(mono == expected, rows, mono)
        # Cross-check the area formula against second differences of exact
        # counts on an aligned progression of dilations, separately per word.
        data = [interval_counts(forms, rows, h * j) for j in range(1, 6)]
        for w in map(''.join, product('01', repeat=len(forms))):
            for u, v, z in zip(data, data[1:], data[2:]):
                require(u[w] - 2 * v[w] + z[w] == 2 * h * h * limit[w], rows, w)
                comparisons += 1
    return cells, comparisons


def strip(x):
    a = 1
    for p in (2, 3):
        while x % p == 0:
            a *= p
            x //= p
    return a, x


def check_groups():
    # Primitive representatives x, y, x+y.  Valuation cutoff 2 for 2 and 3.
    # The cell grid has 7 pieces and the vector table has period 5.
    n = 359
    modulus = 5 * 2**3 * 3**3

    def color(x):
        u = x % modulus
        if u % 8 == 0 or u % 27 == 0:
            return 0
        a, v = strip(u)
        cell = (7 * x - 1) // n
        return (a + 2 * (v % 5) + cell // a) % 3

    def component(v, a):
        return (a + 2 * (v % 5) + (7 * v - 1) // n) % 3

    cases = 0
    for x in range(1, 4 * modulus + 1):
        # Change the interval length too, so that large x still lies in range.
        n = max(359, x + 137)
        a, v = strip(x)
        if a % 8 and a % 27:
            require(color(x) == component(v, a), x, a, v)
            cases += 1
    n = 359
    direct, via = {}, {}
    for x, y in product(range(1, n // 3 + 1), repeat=2):
        if 2 * (x + y) <= n and all(t % 4 and t % 9 for t in (x, y, x + y)):
            direct[x, y] = tuple(map(color, (x, 2*x, 3*x, y, 3*y, 2*x + 2*y)))
    for a, b, c in product((1, 2, 3, 6), repeat=3):
        # Basis (X,K),(0,Y) for a|x, b|y, c|x+y.
        g = gcd(b, c)
        X = a * g // gcd(a, g)
        Y = lcm(b, c)
        K = next(k for k in range(0, Y, b) if (X + k) % c == 0)
        for i in range(1, n // (3 * X) + 1):
            x = X * i
            for j in range((-K*i) // Y + 1, (n//3 - K*i) // Y + 1):
                y = K*i + Y*j
                if 2 * (x + y) > n:
                    continue
                require(x % a == y % b == (x + y) % c == 0, x, y)
                u, v, w = x // a, y // b, (x + y) // c
                if gcd(u * v * w, 6) != 1:
                    continue
                require((x, y) not in via, x, y)
                via[x, y] = (component(u, a), component(u, 2*a), component(u, 3*a),
                             component(v, b), component(v, 3*b), component(w, 2*c))
    require(direct == via and direct, 'sublattice partition')
    return cases, len(via)


def mul(u, v):
    # Heisenberg group, exponential coordinates.
    x, y, z = u
    a, b, c = v
    return (x + a, y + b, z + c + (x * b - y * a) / 2)


def scaled(t, u):
    return tuple(t * x for x in u)


def in_lattice(u):
    x, y, z = u
    return all(v.denominator == 1 for v in (x, y, z + x * y / 2))


def check_splitting():
    checks = 0
    for d in (2, 3, 5, 7):
        for i in range(1, 8):
            a = (F(4*i + 1, 13), F(-i, 7), F(i+5, 11))
            e = (F(-1, 31), F(i, 37), F(2, 41))
            v = (F(1, d), F(-i, d), F(i+1, d))
            b = tuple(x - y - z for x, y, z in zip(a, e, v))
            c = mul(mul(scaled(-1, e), a), scaled(-1, v))[2] - b[2]
            e2, v2 = F(1, 31**2), F(1, d)

            def tail(n):
                return mul((F(0), F(0), n*n*v2), scaled(n, v))

            for n in range(-13, 14):
                left = mul(scaled(n, e), (F(0), F(0), n*n*e2))
                mid = mul(scaled(n, b), (F(0), F(0), n*n*(c - e2 - v2)))
                require(mul(mul(left, mid), tail(n)) == scaled(n, a), n, d, i)
                require(in_lattice(mul(scaled(-1, tail(n)), tail(n + 2*d))), n, d, i)
                checks += 1
    return checks


def check_steps():
    checks = 0
    for base, dim in ((2, 3), (3, 2), (5, 3), (7, 2)):
        M = base**dim
        for p in range(2, 129):
            for w in range(p):
                dist = min(w, p - w)
                reaches = any(2*base*min(t, p-t) >= p
                              for t in ((w * base**j) % p for j in range(dim)))
                require(reaches == (2*M*dist >= p), base, dim, p, w)
                checks += 1
    return checks


if __name__ == '__main__':
    print('polygon cells and count comparisons:', *check_integrals())
    print('decoded positions and retained pairs:', *check_groups())
    print('Heisenberg splittings and period checks:', check_splitting())
    print('circle grid positions:', check_steps())
