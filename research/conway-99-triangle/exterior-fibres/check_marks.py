"""Integer certificate for the marked edge disagreement bound."""

from itertools import combinations_with_replacement
from math import comb

# Range of s, l, A, B, H, Z, U, V, minimum final margin.
CERTIFICATE = [
    (24, 34, 2, 9, 9, 1, 23, 0, 1, 16),
    (35, 44, 3, 59, 97, 6, 118, -3, 7, 6),
    (45, 46, 4, 89, 126, 5, 78, -13, 4, 4),
]


def types():
    for e in range(4):
        for c in range(7 - 2 * e):
            for j in range(max(c, 3), 3 + 2 * e + c):
                for d in range(max(4, j), 9):
                    if j == 3 and d < 4 + min(2, j - c):
                        continue
                    yield e, c, j, d


def permits(x, other_degree, marked):
    e, c, j, d = x
    if marked and c == 0 or not marked and j == c:
        return False
    stronger = not marked and j - c == 2 + 2 * e
    return other_degree + 2 * j >= 14 and d + other_degree + j >= 15 + stronger


def numerator(x, other_degree, marked, row):
    e, c, j, d = x
    _, _, ell, a, b, h, z, u, v, _ = row
    value = a * c + b * e + h * d * (d - 2 * ell) - z
    if x == (0, 1, 3, 6):
        value += u * (j * marked - c)
    if x in ((1, 0, 4, 6), (1, 0, 4, 7)):
        value += v * (j * (other_degree == 6) - comb(d - 4, 2))
    return value


def second_bound(s, ell):
    p, r = divmod(6 * s, 36)
    shell = (36 - r) * p**2 + r * (p + 1)**2
    return 12*s + 2*s*s - shell - (2*ell + 1)*8*s + (60 - s)*ell*(ell + 1)


def main():
    vertices = list(types())
    edges = [
        (x, y, marked)
        for x, y in combinations_with_replacement(vertices, 2)
        for marked in (False, True)
        if permits(x, y[3], marked) and permits(y, x[3], marked)
    ]
    assert len(vertices) == 192 and len(edges) == 15889
    for x, y, _ in edges:
        assert (x[3] - 5) * y[2] + (y[3] - 5) * x[2] >= 0
    print(f"{len(vertices)} types, {len(edges)} pairs with mark status. Mean degree at least 5.")

    covered = []
    for row in CERTIFICATE:
        lo, hi, ell, a, b, h, z, _, v, margin = row
        assert min(a, b, h, v) >= 0
        for x, y, marked in edges:
            left = numerator(x, y[3], marked, row) * y[2]
            right = numerator(y, x[3], marked, row) * x[2]
            assert left + right >= 0
        sizes = range(lo, hi + 1)
        covered.extend(sizes)
        exact = min(z*s - a*10 - b*36 - h*second_bound(s, ell) for s in sizes)
        assert exact == margin > 0
        print(f"s from {lo} through {hi}, minimum margin {exact}.")
    assert covered == list(range(24, 47))


if __name__ == "__main__":
    main()
