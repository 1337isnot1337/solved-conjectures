"""Exact examples and endpoint inequalities for the equal-volume proof."""

from fractions import Fraction as F
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("equal-volume check failed")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def difference(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def circle(t):
    return F(1 - t*t, 1 + t*t), F(2*t, 1 + t*t)


def check_examples():
    # A quadratic on a circle has at most four zeros unless identically zero.
    points = [circle(t) for t in range(-2, 3)]
    require(len(set(points)) == 5)
    for (x, y), (u, v), (w, z) in product(points, repeat=3):
        # Unpinned in six dimensions. The first arc is noncircular.
        a = (3*x, y, 0, 0, 0, 0)
        b = (2, 0, u, v, 0, 0)
        c = (-2, 0, 0, 0, w, z)
        p, q = difference(b, a), difference(c, a)
        require(dot(p, p)*dot(q, q) - dot(p, q)**2 == 27)

        # Pinned in six dimensions. The first two planes are not perpendicular.
        a = (2*x, y, x, 0, 0, 0)
        b = (u, 0, 2*u, v, 0, 0)
        c = (2, 0, 2, 0, w, z)
        aa, bb, cc = dot(a, a), dot(b, b), dot(c, c)
        ab, ac, bc = dot(a, b), dot(a, c), dot(b, c)
        det = aa*bb*cc + 2*ab*ac*bc - aa*bc**2 - bb*ac**2 - cc*ab**2
        require(det == 9)


def check_bounds():
    for r in range(2, 7):
        q = F(r - 2, r - 1)**(r - 1)
        if r <= 4:
            require((r - 1)*q < 1)
        if r == 5:
            require(q < F(1, 3))
            d = F(2*(r - 1), r)
            penalty = 1/(3*d)
            require(((r - 2 - penalty)/(r - 1))**(r - 1) < F(1, r - 1))
        require((r - 1)*q < 2)


if __name__ == "__main__":
    check_examples()
    check_bounds()
    print("Passed both 5 x 5 x 5 grids and the link inequalities through r = 6.")
