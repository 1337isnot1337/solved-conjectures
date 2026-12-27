"""Finite checks for the conic and partial-ovoid arguments. No finite reduction."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def dot(u, v, p):
    return sum(x * y for x, y in zip(u, v)) % p


def cross(u, v, p):
    return tuple((u[j] * v[k] - u[k] * v[j]) % p
                 for j, k in ((1, 2), (2, 0), (0, 1)))


def plane(p):
    return ([(1, y, z) for y, z in product(range(p), repeat=2)]
            + [(0, 1, z) for z in range(p)] + [(0, 0, 1)])


def triangle_sets(p):
    """All sets with the three coordinate points simple.

    Extra points (x,y,1) have x, y and x/y nonzero and separately injective.
    """
    triangle = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for size in range(p):
        for xs in combinations(range(1, p), size):
            for ys in permutations(range(1, p), size):
                if len({x * pow(y, -1, p) % p for x, y in zip(xs, ys)}) == size:
                    yield triangle + [(1, y * pow(x, -1, p) % p, pow(x, -1, p))
                                      for x, y in zip(xs, ys)]


def check_signs(p):
    lines = plane(p)
    incident = {a: [u for u in lines if not dot(a, u, p)] for a in lines}
    count = nonarcs = interpolations = 0
    for points in triangle_sets(p):
        count += 1
        degree = p + 2 - len(points)
        assert degree > 0
        tangents = {}
        for a in points:
            pencils = {u: sum(dot(b, u, p) == 0 for b in points)
                       for u in incident[a]}
            if max(pencils.values()) <= 2:
                tangents[a] = [u for u, k in pencils.items() if k == 1]
                assert len(tangents[a]) == degree
        simple = list(tangents)
        assert simple[:3] == points[:3]
        nonarcs += len(simple) < len(points)

        def value(a, u):
            # Each tangent v gives a linear form on the dual line of a.
            pivot = a.index(1)
            return prod(cross(v, u, p)[pivot] for v in tangents[a]) % p

        root = simple[0]
        scale = {root: 1}
        for a in simple[1:]:
            u = cross(root, a, p)
            scale[a] = -value(root, u) * pow(value(a, u), -1, p) % p
        for a, b in combinations(simple, 2):
            u = cross(a, b, p)
            assert (scale[a] * value(a, u) + scale[b] * value(b, u)) % p == 0

        # On 2t+2 lines the intersections form an interpolation basis.
        # Each product below vanishes on all but one of the intersections.
        if len(simple) >= 2 * degree + 2:
            interpolations += 1
            chosen = simple[:2 * degree + 2]
            terms = []
            for a, b in combinations(chosen, 2):
                u = cross(a, b, p)
                others = [c for c in chosen if c != a and c != b]
                denom = prod(dot(c, u, p) for c in others)
                coeff = (scale[a] * value(a, u))**2 * pow(denom, -1, p) % p
                terms.append((coeff, others))
            for a in simple:
                for u in incident[a]:
                    actual = sum(k * prod(dot(c, u, p) for c in others)
                                 for k, others in terms)
                    assert (actual - (scale[a] * value(a, u))**2) % p == 0
    print(f"q={p}: {count} sets, {nonarcs} nonarcs, {interpolations} interpolations")
    return count, nonarcs, interpolations


def check_pencils(p):
    squares = {x * x % p for x in range(1, p)}
    chi = [0 if i == 0 else (1 if i in squares else -1) for i in range(p)]
    tests = []
    for b, c in product(range(p), repeat=2):
        if (b * b - 4 * c) % p:
            row = [chi[(x * x + b * x + c) % p] for x in range(p)]
            assert sum(row) == -1
            tests.append(row)
    for f, g in product(tests, repeat=2):
        corr = sum(x * y for x, y in zip(f, g))
        assert corr >= 0 or corr**2 <= 36 * p
        hits = sum(x == y == 1 for x, y in zip(f, g))
        assert 4 * hits >= p - 2 + corr - 16
    print(f"q={p}: {len(tests)**2} ordered pairs of quadratic tests")


def check_polar_pairs():
    """All partial ovoids through a fixed point in W(3,3)."""
    q = 3
    affine = [(1, *xyz) for xyz in product(range(q), repeat=3)]
    points = affine + [(0, *xyz) for xyz in plane(q)]

    def pairing(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return (a*h - d*e + b*g - c*f) % q

    def polar(x, y):
        return frozenset(z for z in points if not pairing(x, z)
                         and not pairing(y, z))

    pairs = set()
    for x, y in combinations(points, 2):
        if pairing(x, y):
            line = polar(x, y)
            a, b = tuple(line)[:2]
            opposite = polar(a, b)
            assert len(line) == len(opposite) == q+1
            assert not (line & opposite) and x in opposite and y in opposite
            pairs.add(frozenset((line, opposite)))
    assert len(pairs) == q*q*(q*q+1)//2

    def visit(chosen, candidates):
        empty = weight = 0
        for line, opposite in pairs:
            m = len(line & chosen)
            n = len(opposite & chosen)
            assert not m or not n
            if m+n:
                weight += comb(m+n-1, 2)
            else:
                empty += 1
        assert empty + weight == comb(q*q+1-len(chosen), 2)
        count = 1
        for i, x in enumerate(candidates):
            remaining = [y for y in candidates[i+1:] if pairing(x, y)]
            count += visit(chosen | {x}, remaining)
        return count

    total = visit({(0, 0, 0, 1)}, affine)
    print(f"q={q}: {len(pairs)} polar pairs, {total} sets through a fixed point")


def check_constants():
    # Divide by the leading power of q and use the largest 1/sqrt(q).
    r = Fraction(1, 1000)
    assert (1+r**2)/2 + 8*r <= Fraction(51, 100)
    assert 16*r*(1+r**2) + Fraction(1, 4) <= Fraction(51, 100)
    assert 16*r*(1+r**2) <= Fraction(17, 1000)
    assert Fraction(17, 1000) + Fraction(1, 2) < Fraction(13, 25)
    assert Fraction(13, 25) > (1+3*r**2)/2
    cost = (1+r**2)*(Fraction(38, 81) + 2*(17+r**2)*r/9)
    assert cost < Fraction(237, 500)
    assert Fraction(237, 500) / Fraction(12, 25) < Fraction(99, 100)
    assert Fraction(12, 25)/8 <= Fraction(1, 16)
    assert (1-r/4)/100 > r**2*(1+r**4)*(1+r**2)
    assert (1-2*r**2-6*r)/4 - 4*r**2 > r/2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_constants()
    check_polar_pairs()
    for p in (3, 5, 7):
        counts = check_signs(p)
        if p == 7:
            assert all(counts)
    for p in (3, 5, 7, 11, 13, 17, 19):
        check_pencils(p)
