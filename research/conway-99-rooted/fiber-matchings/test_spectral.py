"""Integer polynomial checks and exact controls for SPECTRUM.md."""

from fractions import Fraction

from spectral import defaults, signs, singleton, spectral


def moments():
    cases = [
        (14, 1, 1, 4, [-64, -896, -3824, -3472, -1549]),
        (20, 2, 2, 5, [-64, -1152, -6320, -4272, -4305]),
        (25, 3, 3, 6, [-64, -1408, -9728, -10856, -5142]),
        (25, 5, 2, 6, [-64, -1408, -9872, -9920, -5095]),
        (25, 2, 5, 6, [-64, -1408, -9872, -7904, -18703]),
    ]
    for n, u, v, shift, coeff in cases:
        for x in range(-2, 3):
            p = Fraction(x+shift)
            a = 3*(p-4)-Fraction(7, 4)
            z = [t*t+Fraction(t, 2) for t in [p]+[3]*u+[-4]*v]
            value = 12*p*n + a*sum(z) + (n-len(z))*a*a/4 - sum(t*t for t in z)
            assert 64*value == sum(c*x**i for i, c in enumerate(reversed(coeff)))
        if shift == 4:
            assert max(coeff) < 0
        else:
            b = coeff[2]-(shift-4)*coeff[1]
            assert b < 0 and coeff[3]**2 < 4*b*coeff[4]


def patch(edges, length, sign):
    # A specified block with a centered eigenvector, without assuming 99 points.
    n = 2*length
    block = [[0]*n for _ in range(n)]
    for i, j in edges:
        block[i][j] = block[j][i] = 1
    eq = []
    for i in range(length):
        for j in range(length, n):
            constraint = [int(x in (i, j)) for x in range(n)]
            eq.append(constraint+[x+y for x, y in zip(block[i], block[j])])
    candidates = {s: (q, c) for q, s, c in defaults(eq, n)}
    assert candidates[-sign] == (0, block)
    q, c = candidates[sign]
    assert q == 1 and list(signs(c, sign)) == [block]
    for i in range(n):
        assert singleton(eq, i, n) == block[i]


def controls():
    # The negative eigenvector on the bipartite complement of Fano incidence.
    patch([(i, 7+j) for i in range(7) for j in range(7)
           if (i-j) % 7 not in (0, 1, 3)], 7, 1)
    # Two sides of the norm-14 positive eigenvector, joined at the centers.
    side = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4),
            (1, 5), (3, 5), (2, 6), (4, 6), (5, 6)]
    patch(side+[(7+i, 7+j) for i, j in side]+[(0, 7)], 7, -1)
    # Isolated sign checks. The first matrix has two components, and the
    # second one prescribes inconsistent relative signs around a triangle.
    h = Fraction(1, 2)
    q = h/2
    assert list(signs([[1, h, h], [h, q, q], [h, q, q]], 1)) == [
        [[0]*3 for _ in range(3)], [[0, 1, 1], [1, 0, 0], [1, 0, 0]]]
    assert not list(signs([[q, q, q], [q, q, 3*q], [q, 3*q, q]], 1))
    assert spectral(["0"*99]*74 + [None]*25) is None


if __name__ == "__main__":
    moments()
    controls()
    print("Five quartics and both rank-one orientation controls passed.")
