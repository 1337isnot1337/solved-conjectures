"""Finite checks for the projection and rectangle calculations.

Run with assertions enabled. All coordinates are over prime fields.
This tests identities and finite examples, not asymptotic estimates.
"""

from itertools import combinations, product
from random import Random


def points(d, q):
    for i in range(d + 1):
        for tail in product(range(q), repeat=d - i):
            yield (0,) * i + (1,) + tail


def spaces(d, q, r):
    # Row-reduced bases, with free entries only after the pivot in a row
    # and outside the pivot columns of the whole matrix.
    for piv in combinations(range(d + 1), r):
        cells = [(i, j) for i, a in enumerate(piv) for j in range(a+1, d+1) if j not in piv]
        for vals in product(range(q), repeat=len(cells)):
            rows = [[0] * (d + 1) for _ in range(r)]
            for i, j in enumerate(piv):
                rows[i][j] = 1
            for (i, j), v in zip(cells, vals):
                rows[i][j] = v
            yield rows


def dot(x, y, q):
    return sum(a*b for a, b in zip(x, y)) % q


def normalized(x, q):
    inv = pow(next(a for a in x if a), -1, q)
    return tuple((a*inv) % q for a in x)


def cut_and_project(d, q, rng):
    pts = list(points(d, q))
    n = len(pts)
    sides = [set(rng.sample(range(n), k)) for k in (1, n//6, n//2, n-1, n)]
    cuts, collisions = [0]*len(sides), [0]*len(sides)
    incidences = 0
    for i, z in enumerate(pts):
        pivot = z.index(1)
        fibers = {}
        dual = {j for j, v in enumerate(pts) if dot(v, z, q) == 0}
        for a, u in enumerate(pts):
            if i == a:
                continue
            lift = [(u[k] - z[k]*u[pivot]) % q for k in range(d+1) if k != pivot]
            w = normalized(lift, q)
            fibers.setdefault(w, set()).add(a)
            for j in dual:
                y = pts[j]
                assert (dot(u, y, q) == 0) == (dot(w, y[:pivot] + y[pivot+1:], q) == 0)
                incidences += 1
        assert len(fibers) == len(dual) == (n-1)//q
        assert all(len(fiber) == q for fiber in fibers.values())
        for b, side in enumerate(sides):
            cuts[b] += (n*len(dual & side) - len(dual)*len(side))**2
            counts = [len(f & side) for f in fibers.values()]
            pairs = sum(v*(v-1)//2 for v in counts)
            assert len(side - {i}) - sum(v > 0 for v in counts) <= pairs
            collisions[b] += pairs
    for side, total, count in zip(sides, cuts, collisions):
        assert total == n * q**(d-1)*len(side)*(n-len(side))
        assert count == (q-1)*len(side)*(len(side)-1)//2
    return incidences


def rectangles(d, q):
    pts = list(points(d, q))
    loc = {x: i for i, x in enumerate(pts)}
    full = (1 << len(pts)) - 1
    perp = [sum(1 << i for i, y in enumerate(pts) if dot(x, y, q) == 0) for x in pts]
    total = intersections = 0
    for r in range(1, d+1):
        masks = set()
        coeff = list(points(r-1, q))
        for rows in spaces(d, q, r):
            A, B = full, 0
            for row in rows:
                A &= perp[loc[tuple(row)]]
            for x in coeff:
                w = tuple(dot(x, col, q) for col in zip(*rows))
                # The pivot columns preserve the leading nonzero coordinate.
                B |= 1 << loc[w]
            assert A.bit_count() == (q**(d+1-r)-1)//(q-1)
            assert B.bit_count() == (q**r-1)//(q-1)
            for a, b in masks:
                n = (a & A).bit_count() * (b & B).bit_count()
                assert n <= (q**(r-1)-1)//(q-1)*((q**(d-r)-1)//(q-1))
                assert n <= 4*q**(d-3)
                intersections += 1
            masks.add((A, B))
        num = den = 1
        for i in range(r):
            num *= q**(d+1-i)-1
            den *= q**(r-i)-1
        assert len(masks) * den == num
        total += len(masks)
    return total, intersections


if __name__ == "__main__":
    assert __debug__
    rng = Random(1531)
    a = b = c = 0
    for d, q in ((3, 2), (3, 3), (4, 2), (4, 3), (5, 2)):
        checks = cut_and_project(d, q, rng)
        spaces_checked, pairs = rectangles(d, q)
        a += checks
        b += spaces_checked
        c += pairs
        print("dimension", d, "prime", q, "incidences", checks,
              "rectangles", spaces_checked, "pairs", pairs)
    print("Totals", a, b, c)
