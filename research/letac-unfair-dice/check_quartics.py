"""Exact arithmetic for the auxiliary quartic reduction. Python 3.12+, no packages."""

from fractions import Fraction as Q
from itertools import permutations
from math import comb


def determinant(matrix):
    """Integer Leibniz formula, skipping zero terms."""
    n = len(matrix)
    ans = 0
    for perm in permutations(range(n)):
        term = 1
        for i, j in enumerate(perm):
            term *= matrix[i][j]
            if not term:
                break
        if term:
            parity = sum(j > k for i, j in enumerate(perm) for k in perm[i + 1:]) % 2
            ans += (-1 if parity else 1) * term
    return ans


def discriminant(p):
    # For a monic quartic the discriminant is Res(p,p') with positive sign.
    matrix = []
    for row, copies in [(p, 3), ([i * p[i] for i in range(1, 5)], 4)]:
        for j in range(copies):
            matrix.append([0] * j + list(reversed(row)) + [0] * (copies - j - 1))
    return determinant(matrix)


def polynomial(s, b):
    # Constant coefficient first. Its values at 0 and 1 are -1 and 1.
    return (-1, b, 1 + s - b, -s, 1)


def positive_at_minus_phi(p):
    # Evaluate at -phi, where phi^2=phi+1. The result is v+u phi.
    u, v = 0, 0
    for c in reversed(p):
        u, v = -u - v, c - u
    a = 2 * v + u
    # Sign of a + u sqrt(5).
    return (a > 0 and a * a > 5 * u * u) or (u > 0 and a * a < 5 * u * u)


def at_rational(p, m, n):
    return sum(c * m**i * n**(4 - i) for i, c in enumerate(p))


def candidates():
    # |root| < 1+phi < 8/3. Bounds rounded outwards.
    for s in range(-10, 11):
        for b in range(-75, 76):
            p = polynomial(s, b)
            if not at_rational(p, 44, 125) < 0 < at_rational(p, 81, 125):
                continue
            if positive_at_minus_phi(p) and discriminant(p) < 0:
                yield s, b


# A Gaussian rational is a pair of rational numbers. No floating-point evaluation.
def evaluate(poly, center):
    x, y = center
    u, v = Q(0), Q(0)
    for c in reversed(poly):
        u, v = u * x - v * y + c, u * y + v * x
    return u, v


def modulus_above(poly, center, radius, threshold):
    # For |z| and |center| below 3, use the telescoping bound for z^j-center^j.
    cost = sum(i * abs(c) * 3**(i - 1) for i, c in enumerate(poly) if i)
    a, b = evaluate(poly, center)
    return a*a + b*b > (threshold + cost * radius)**2


def certify_root(poly, center, radius):
    # Rouche: the linear term of p(center+t) dominates on |t|=radius.
    x, y = center
    assert y > radius and x*x + y*y < (3 - radius)**2
    taylor = []
    for j in range(5):
        shifted = [comb(i, j) * poly[i] for i in range(j, 5)]
        taylor.append(evaluate(shifted, center))
    left = max(map(abs, taylor[1])) * radius
    right = sum((abs(a) + abs(b)) * radius**j
                for j, (a, b) in enumerate(taylor) if j != 1)
    assert left > right


def multiply(u, v, p):
    # Work with integer representatives in Z[T] modulo p.
    w = [0] * 7
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i+j] += a * b
    for i in range(6, 3, -1):
        c = w[i]
        for j, a in enumerate(p):
            w[i-4+j] -= c * a
    assert w[4:] == [0, 0, 0]
    return tuple(w[:4])


def opposite(u):
    a, b, c, d = u
    return (1-a, -b, -c, -d)


def certify_closure(key, scaled_center):
    p = polynomial(*key)
    center = tuple(Q(n, 10**12) for n in scaled_center)
    radius = Q(1, 10**10)
    certify_root(p, center, radius)

    def above(v, h):
        return modulus_above(v, center, radius, h)

    z = (0, 1, 0, 0)
    pool = {z, opposite(z)}
    while True:
        extended = set(pool)
        for v in pool:
            assert opposite(v) in pool and above(v, Q(4, 3))
            for u in pool:
                w = multiply(u, v, p)
                if not (above(w, 3) and above(opposite(w), 3)):
                    extended.update([w, opposite(w)])
        if extended == pool:
            return len(pool)
        assert len(extended) < 100
        pool = extended


def main():
    # y=81/125 violates 2y(1-y+y^2)<1.
    y = Q(81, 125)
    assert 2 * y * (1 - y + y*y) > 1
    roots = {(3, 0): (1397845988986, 1321051346986),
             (5, -1): (2339092837762, 446630099998)}
    surviving = list(candidates())
    print("After the signs and discriminant:", surviving)
    for key, center in roots.items():
        size = certify_closure(key, center)
        print(f"Excluded {key} by a closed set with {size} small representatives.")
        surviving.remove(key)
    print("Remaining necessary possibilities (s,b):", surviving)
    assert surviving == [(1, 2), (1, 3), (2, 1), (2, 2), (2, 3),
                         (3, 1), (3, 2), (4, 0), (4, 1)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so all assertions stay enabled.")
    main()
