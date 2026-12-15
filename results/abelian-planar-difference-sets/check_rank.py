"""Small exact checks for the rank argument, independent of the general proof."""

from itertools import combinations, product
from math import isqrt


def check_plane():
    points = list(product(range(3), repeat=2))
    lines = {
        frozenset((x, y) for x, y in points if (a*x + b*y + c) % 3 == 0)
        for a, b, c in product(range(3), repeat=3) if a or b
    }
    assert len(lines) == 12
    for x in points:
        pencil = [line for line in lines if x in line]
        assert len(pencil) == 4
        for y in points:
            assert sum(y in line for line in pencil) == (4 if x == y else 1)
    for size in range(3, 9):
        for support in combinations(points, size):
            if not any(set(support) <= line for line in lines):
                assert any(len(set(support) & line) == 2 for line in lines)
    print("All four-line pencils and proper spanning supports checked.")


def multiply(z, w):
    """Coordinates in the basis 1, omega."""
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c - b*d


def check_coefficients(g):
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    small = set()
    count = 0
    for r, s in product(range(-65, 66), repeat=2):
        h = r*r - r*s + s*s
        if h < 7 or h % 2 == 0 or h % 3 == 0:
            continue
        if isqrt(4*g*h - 3)**2 != 4*g*h - 3:
            continue
        z = r, s
        cube = multiply(z, multiply(z, z))
        assert cube[1] == 3*r*s*(r-s)
        assert 2*cube[0] - cube[1] == (2*r-s)*(r+s)*(r-2*s)
        for unit in units:
            a, b = multiply(unit, cube)
            assert (2*a-b)**2 + 3*b*b == 4*h**3
            if g == 3:
                a, b = multiply((-3, -6), (a, b))
            assert b % g == 0
            if abs(b) < 5*g:
                small.add((h, abs(b)//g))
            count += 1
    assert small == ({(7, 1)} if g == 1 else set())
    print(f"g={g}, {count} checks, small (h, k/g) pairs {sorted(small)}")


if __name__ == "__main__":
    check_plane()
    check_coefficients(1)
    check_coefficients(3)
