"""Exact auxiliary checks for the local ladder bound in MOMENT.md."""

from itertools import product
from math import prod


def require(claim, where):
    if not claim:
        raise ArithmeticError(where)


def matrix(n, points):
    # Link of zero. Row h is restricted to columns in points.
    return [tuple(i for i, a in enumerate(points) if (h + a) % n in points)
            for h in range(n)]


def test_fraction(rows, sizes):
    # f_i = sizes[i]^7. Return numerator and denominator of the
    # twelfth power of the norm ratio. Zero vectors are omitted.
    denom = sum(u**12 for u in sizes)**7
    require(denom > 0, "zero vector")
    f = [u**7 for u in sizes]
    return sum(sum(f[i] for i in row)**3 for row in rows)**4, denom


def separation():
    n = 25
    points = (3, 4, 5, 6, 9, 11, 14, 18, 22)
    rows = matrix(n, points)
    m = len(points)
    require(sum(len(v)**3 for v in rows) == 1413, "E3 mod 25")
    count = 0
    for sizes in product((0, 1), repeat=m):
        if not any(sizes):
            continue
        numerator, denom = test_fraction(rows, sizes)
        require(n**6 * numerator < m**15 * denom, "indicator separation")
        count += 1
    sizes = (49, 48, 49, 49, 49, 49, 50, 48, 50)
    numerator, denom = test_fraction(rows, sizes)
    require(1000*n**6*numerator > 1004*m**15*denom, "strict weighted bound")
    print("mod 25 indicators below target", count, "weighted ratio > 1.004")

    n = 23
    points = (0, 1, 2, 3, 8, 13, 17)
    m = len(points)
    rows = matrix(n, points)
    e2 = sum(len(v)**2 for v in rows)
    e3 = sum(len(v)**3 for v in rows)
    require(m**5 > n**3, "mod 23 size")
    require(n**3*e2**4 < m**15, "mod 23 energy")
    require(n**3*e3**2 > m**11, "mod 23 third moment")
    print("mod 23 E2, E3", e2, e3)


def rooted_counts(w, width):
    # Independently choose each column. The value of row zero is pinned.
    # A bit records whether a host row contains all columns in a triple.
    k = len(w)
    triples = tuple(product(range(width), repeat=3))
    poles = {t: sum((1 << i) for i, v in enumerate(w)
                    if all((v >> j) & 1 for j in t)) for t in triples}
    out = [0]*k
    for labels in product(range(width), repeat=5):
        y = labels + labels[:2]
        weight = prod(poles[y[i:i+3]].bit_count() for i in range(1, 5))
        if weight:
            mask = poles[labels[:3]]
            for i in range(k):
                if mask & (1 << i):
                    out[i] += weight
    return out


def hosts():
    count = tests = 0
    for height, width in ((2, 3), (3, 3), (4, 2)):
        for w in product(range(1 << width), repeat=height):
            ls = rooted_counts(w, width)
            count += 1
            for mask, value in zip(w, ls):
                cols = [j for j in range(width) if mask & (1 << j)]
                rows = [tuple(i for i, j in enumerate(cols) if v & (1 << j))
                        for v in w]
                if not cols:
                    require(value == 0, "isolated root")
                for u in product((0, 1, 2), repeat=len(cols)):
                    if not any(u):
                        continue
                    numerator, denom = test_fraction(rows, u)
                    require(value * denom >= numerator, (w, mask, u))
                    tests += 1
    print("labelled hosts", count, "rooted tests", tests)


if __name__ == "__main__":
    separation()
    hosts()
