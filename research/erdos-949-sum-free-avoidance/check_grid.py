"""Rational bookkeeping checks for the proof in GRID.md. No set theory tests."""

from fractions import Fraction as Q
from itertools import product


def require(condition):
    if not condition:
        raise ValueError("invalid coefficient or midpoint")


def dot(x, v):
    return sum(a * b for a, b in zip(x, v, strict=True))


def test(d, mesh):
    require(d >= 2 and d & (d - 1) == 0)
    basis = [tuple(Q(i == j) for j in range(d)) for i in range(d)]
    signs = set(product((-1, 1), repeat=d))
    directions = signs | set(basis)
    known = {tuple(s * a for a in row) for row in basis for s in (-1, 1)}
    count = 0

    def midpoint(f, g, v):
        nonlocal count
        require(f in known and g in known and v in directions)
        p = dot(f, v)
        require(p == dot(g, v) and p != 0)
        h = tuple((a + b) / 2 for a, b in zip(f, g, strict=True))
        require(any(h) and dot(h, v) == p)
        # Include arbitrary unequal affine constants, then vary a line parameter.
        x = tuple(Q(j + 1, j + 3) for j in range(d))
        y = tuple(a - Q(7, 3) * b for a, b in zip(x, v, strict=True))
        c, e = Q(11, 13), Q(-3, 5)
        require(dot(h, x) + dot(h, y) + c + e == dot(f, x) + c + dot(g, y) + e)
        known.add(h)
        count += 1
        return h

    for s in signs:
        rows = [tuple(s[i] * a for a in basis[i]) for i in range(d)]
        while len(rows) > 1:
            rows = [midpoint(f, g, s) for f, g in zip(rows[::2], rows[1::2], strict=True)]
        require(rows[0] == tuple(Q(a, d) for a in s))

    def construct(t):
        if t in known:
            return t
        j = next(i for i, a in enumerate(t) if a)
        order = [j] + [i for i in range(d) if i != j]

        def interpolate(k, row):
            if row in known:
                return row
            i = order[k]
            ends = []
            for s in (-1, 1):
                endpoint = row[:i] + (Q(s, d),) + row[i + 1:]
                ends.append(interpolate(k - 1, endpoint))
            left, right = ends
            v = basis[j if k else order[1]]
            while row != left and row != right:
                middle = midpoint(left, right, v)
                if middle[i] <= row[i]:
                    left = middle
                else:
                    right = middle
            require(row in known)
            return row

        return interpolate(d - 1, t)

    grid = [Q(i, d * mesh) for i in range(-mesh, mesh + 1)]
    targets = 0
    for t in product(grid, repeat=d):
        if any(t):
            require(construct(t) == t and t in known)
            targets += 1
    require((Q(0),) * d not in known)
    require(targets == (2 * mesh + 1) ** d - 1)

    # A common rescaling for three rational coefficients with odd denominators.
    a = Q(105, 1024 * d)
    for coeff in (Q(7, 3), Q(-4, 5), Q(1, 7)):
        for t in (Q(1), Q(3, 8), Q(5, 16)):
            value = a * t * coeff
            row = (value,) + (Q(0),) * (d - 1)
            require(0 < abs(value) <= Q(1, d))
            require(construct(row) == row and row[0] / a == t * coeff)
    return targets, count


if __name__ == "__main__":
    for dim, denominator in ((2, 8), (4, 2)):
        targets, operations = test(dim, denominator)
        print(f"d={dim}, nonzero grid points={targets}, midpoint operations={operations}")
