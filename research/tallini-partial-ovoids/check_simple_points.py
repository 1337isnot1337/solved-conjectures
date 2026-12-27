"""Finite checks for the conic and partial-ovoid arguments. No finite reduction."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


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


def check_constants():
    # Divide by the leading power of q and take r = 1/sqrt(q) at its maximum.
    r = Fraction(1, 1000)
    assert Fraction(15, 16) - Fraction(1, 144) > (1 + r**2) / 2 + Fraction(1, 3)
    assert (1 + r**2) * (2 * r / 1000 + r**2) <= 4 * r**2
    assert 55 / (1 - 16 * r / 1000) < 56
    assert (144 + 64 * 56) * 4 * r**2 < Fraction(1, 50)
    assert 1 - r / 12 - Fraction(3, 64) >= Fraction(15, 16)
    assert (1 - 2 * r**2 - 6 * r) / 4 - 4 * r**2 > 2 * (r**2 + Fraction(1, 16))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_constants()
    for p in (3, 5, 7):
        counts = check_signs(p)
        if p == 7:
            assert all(counts)
    for p in (3, 5, 7, 11, 13, 17, 19):
        check_pencils(p)
