#!/usr/bin/env python3
"""Check a tetrahedral lower certificate for the eight signed lag averages, with integer arithmetic."""

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path


PAIRS = tuple(combinations(range(4), 2))
ORDERS = tuple(permutations(range(4)))


def roots(scale):
    """x >= 0 and y <= 0 follow from whole-profile reversal and color exchange."""
    assert scale > 0 and scale % 12 == 0
    for z_sign in (1, -1):
        signs = (1, -1, z_sign)
        for order in permutations(range(3)):
            vertices = [(0, 0, 0)]
            for n in (1, 2, 3):
                point = [0, 0, 0]
                for coordinate in order[:n]:
                    point[coordinate] = signs[coordinate] * (scale // (2*n))
                vertices.append(tuple(point))
            yield tuple(vertices)


def middle_slice(vertices, scale, limit):
    """Triangulate the part with -y <= limit. All inside vertices of a root have y = 0."""
    inside = [p for p in vertices if -p[1] <= limit*scale]
    outside = [p for p in vertices if p not in inside]
    assert 1 <= len(inside) <= 3 and all(p[1] == 0 for p in inside)

    def intersection(p, q):
        t = limit*scale / (-q[1])
        assert 0 < t < 1
        coords = [(1-t)*v + t*w for v, w in zip(p, q)]
        assert all(x.denominator == 1 for x in coords)
        return tuple(int(x) for x in coords)

    if len(inside) == 1:
        p = inside[0]
        return [(p, *(intersection(p, q) for q in outside))]
    if len(inside) == 3:
        base = inside
        top = [intersection(p, outside[0]) for p in inside]
    else:
        p, q = inside
        u, v = outside
        base = (p, intersection(p, u), intersection(p, v))
        top = (q, intersection(q, u), intersection(q, v))
    a, b, c = base
    d, e, f = top
    return [(a, b, c, f), (a, b, e, f), (a, d, e, f)]


def volume_six(vertices):
    a, b, c = [tuple(x-y for x, y in zip(p, vertices[0])) for p in vertices[1:]]
    return abs(a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
               + a[2]*(b[0]*c[1]-b[1]*c[0]))


def check_chamber(vertices, scale):
    """Both endpoints of each allowed mask-11 mass interval must be affine on this chamber."""
    means = [heights(p, scale) for p in vertices]
    for i, j in PAIRS:
        for values in ([a[i]-a[j] for a in means], [a[i]+a[j]-scale for a in means]):
            assert min(values) >= 0 or max(values) <= 0


def bisect(vertices):
    """Use the first longest edge in lexicographic order, exactly as recorded in the tree."""
    def length(pair):
        v, w = (vertices[i] for i in pair)
        return sum((a-b)**2 for a, b in zip(v, w))

    i, j = max(PAIRS, key=length)
    sums = [a+b for a, b in zip(vertices[i], vertices[j])]
    assert all(x % 2 == 0 for x in sums)
    midpoint = tuple(x // 2 for x in sums)
    left, right = list(vertices), list(vertices)
    left[i] = right[j] = midpoint
    return tuple(left), tuple(right)


def heights(point, scale):
    x, y, z = point
    half = scale // 2
    return (half+x+y+z, half+x-y-z, half-x-y+z, half-x+y-z)


def endpoints(a, b, scale):
    """The four integer mask masses at the two possible extremes of the joint 11 mass."""
    def masks(d):
        out = (scale-a-b+d, b-d, a-d, d)
        assert min(out) >= 0 and sum(out) == scale
        return out

    return masks(max(0, a+b-scale)), masks(min(a, b))


def order_control(left, right, order):
    """Twice the symmetric bilinear control for both moments and the ordered integral."""
    before_l = before_r = first_l = first_r = 0
    mx = my = cross = 0
    for mask in order:
        x, y = divmod(mask, 2)
        l, r = left[mask], right[mask]
        block = before_l*r + before_r*l + l*r
        mx += x*block
        my += y*block
        cross += (1-y)*(first_l*r + first_r*l + x*l*r)
        before_l += l
        before_r += r
        first_l += x*l
        first_r += x*r
    return mx, my, cross


@lru_cache(maxsize=4096)
def pair_polynomials(ai, aj, bi, bj, scale):
    left0, left1 = endpoints(ai, aj, scale)
    right0, right1 = endpoints(bi, bj, scale)
    left_sum = tuple(x+y for x, y in zip(left0, left1))
    right_sum = tuple(x+y for x, y in zip(right0, right1))
    out = []
    for order in ORDERS:
        low = order_control(left0, right0, order)
        high = order_control(left1, right1, order)
        four_mid = order_control(left_sum, right_sum, order)
        quadratic = tuple(2*(l+h)-m for l, h, m in zip(low, high, four_mid))
        linear = tuple(h-l-q for l, h, q in zip(low, high, quadratic))
        out.append((low, linear, quadratic))
    return out


def floor_minimum(c, b, a):
    if a > 0 and 0 < -b < 2*a:
        return c - ((b*b + 4*a-1) // (4*a))
    return min(c, c+b+a)


def pair_bound(ai, aj, bi, bj, scale, terms):
    alpha, beta, gamma = terms
    minima = []
    for row in pair_polynomials(ai, aj, bi, bj, scale):
        c, b, a = (alpha*m + beta*n + gamma*x for m, n, x in row)
        minima.append(floor_minimum(c, b, a))
    return min(minima)


def read_dual(row, denominator):
    assert len(row) == 20 and all(type(x) is int for x in row)
    weights = row[:8]
    assert min(weights) >= 0 and sum(weights) == denominator
    w = dict(zip(range(-4, 4), weights))
    delta = {k: w[k]-w[k-1] for k in range(-3, 4)}
    expected = [-delta[0]] * 4
    terms = {}
    for p, (i, j) in enumerate(PAIRS):
        coefficients = (row[8+2*p], row[9+2*p], delta[j-i]-delta[i-j])
        terms[i,j] = coefficients
        expected[i] -= delta[i-j] + coefficients[0]
        expected[j] -= delta[i-j] + coefficients[1]
    assert expected == [0]*4, "shared first-moment coefficients do not match the band weights"
    return w, delta, terms


def constant_control(a, b, scale, w, delta):
    total = 0
    for i in range(4):
        for j in range(4):
            d = j-i
            product = a[i]*(scale-b[j]) + b[i]*(scale-a[j])
            total += w[d-1]*product
            if i == j:
                total += delta[0]*(scale*(a[i]+b[i])-a[i]*b[i])
            if i > j:
                total += delta[d]*(product + scale*(a[j]+b[j]))
    return total


def control_bound(a, b, scale, dual):
    w, delta, terms = dual
    total = constant_control(a, b, scale, w, delta)
    for (i,j), coeff in terms.items():
        total += pair_bound(a[i], a[j], b[i], b[j], scale, coeff)
    return total


def check(payload, target, strip=None):
    scale, denominator = payload['scale'], payload['den']
    assert type(denominator) is int and denominator > 0 and type(scale) is int
    duals = [read_dual(row, denominator) for row in payload['duals']]
    normalizer = 4 * denominator * scale**2
    target_numerator, target_denominator = target.as_integer_ratio()
    counts = {'coarse': 0, 'dual': 0}
    smallest = None

    def visit(vertices, node):
        nonlocal smallest
        if isinstance(node, list):
            assert len(node) == 2
            for child, subproof in zip(bisect(vertices), node):
                visit(child, subproof)
            return
        assert type(node) is int
        if node == -1:
            v = Fraction(min(x[0] for x in vertices), scale)**2
            assert Fraction(11,32) + 3*v/4 - v*v/2 >= target
            counts['coarse'] += 1
            return
        assert 0 <= node < len(duals)
        corners = [heights(t, scale) for t in vertices]
        assert all(min(a) >= 0 and max(a) <= scale and sum(a) == 2*scale for a in corners)
        for a,b in combinations_with_replacement(corners, 2):
            bound = control_bound(a, b, scale, duals[node])
            assert bound * target_denominator >= normalizer * target_numerator, (node, a, b)
            smallest = bound if smallest is None else min(smallest, bound)
        counts['dual'] += 1

    chambers = list(roots(scale))
    for chamber in chambers:
        check_chamber(chamber, scale)
    domain = [s for chamber in chambers for s in middle_slice(chamber, scale, strip)] if strip else chambers
    half = Fraction(1, 2)
    volume = (half**3 - (half - (strip or half))**3) / 3
    assert all(volume_six(s) > 0 for s in domain)
    assert sum(map(volume_six, domain)) == 6*scale**3*volume
    assert len(domain) == len(payload['trees'])
    for tetrahedron, tree in zip(domain, payload['trees']):
        visit(tetrahedron, tree)
    return counts, Fraction(smallest, normalizer)


def check_identities():
    """Check all eight band coordinates and the polarized pair cost against direct integrals."""
    from check_joint_moments import band_values, joint_data

    scale = 12
    left, right = (1, 3, 2, 6), (4, 3, 4, 1)
    midpoint = tuple(Fraction(a+b, 2) for a, b in zip(left, right))
    for order in ORDERS:
        def direct(lengths):
            word = [(divmod(mask, 2), Fraction(lengths[mask], scale)) for mask in order]
            return joint_data(word)[2:5]
        expected = [scale**2*(4*m-l-r) for l, r, m in zip(direct(left), direct(right), direct(midpoint))]
        assert tuple(expected) == order_control(left, right, order)

    # An affine expression in the ten moments agrees identically if it agrees on this basis.
    for a in ((1, 9, 4, 10), (7, 6, 8, 3)):
        means = [Fraction(t, scale) for t in a]
        for k in range(-4, 4):
            w = {s: int(s == k) for s in range(-4, 4)}
            delta = {s: w[s]-w[s-1] for s in range(-3, 4)}
            g = [-delta[0] - sum(delta[-abs(j-i)] for j in range(4) if i != j) for i in range(4)]
            for t in range(-1, 10):
                m = [Fraction(t == i) for i in range(4)]
                x = {pair: Fraction(t == i+4) for i, pair in enumerate(PAIRS)}
                value = constant_control(a, a, scale, w, delta) / Fraction(2*scale**2)
                value += sum(c*n for c, n in zip(g, m))
                value += sum((delta[j-i]-delta[i-j])*v for (i,j), v in x.items())
                assert value == 2*band_values(means, m, x)[k+4]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python so the exact assertions run.')
    check_identities()
    directory = Path(__file__).resolve().parent
    cases = [('eight-band-cover.json', Fraction(44, 125), None),
             ('central-half-cover.json', Fraction(381, 1000), Fraction(1, 40))]
    for name, target, strip in cases:
        data = json.loads((directory / name).read_text())
        counts, lower = check(data, target, strip)
        print(f"{name}: verified {counts['dual']} weighted-sum and {counts['coarse']} four-band leaves at {target}.")
        print(f"Smallest weighted-sum control value {lower} ({float(lower):.12f}).")
