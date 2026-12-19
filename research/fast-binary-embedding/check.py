"""Finite algebra checks for (2) and (13). No probabilistic test."""

from fractions import Fraction
from math import isqrt
from random import Random


def require(test, message):
    if not test:
        raise ValueError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def h(i, j):
    return (-1) ** (i & j).bit_count()


def walsh(x):
    out = list(x)
    half = 1
    while half < len(out):
        for k in range(0, len(out), 2 * half):
            for j in range(k, k + half):
                a, b = out[j], out[j + half]
                out[j], out[j + half] = a + b, a - b
        half *= 2
    return out


def circuit(x, signs, xi, g):
    # Toy Q is a cyclic row permutation of the normalized Walsh matrix.
    m, copies = len(xi), len(xi[0])
    padded = x + [0] * (len(signs) * m - len(x))
    p = [0] * m
    for k, (d1, d2, d3) in enumerate(signs):
        w = walsh([d1[j] * padded[k * m + j] for j in range(m)])
        w = [d3[j] * w[(j + 1) % m] for j in range(m)]
        w = walsh(w[-1:] + w[:-1])
        for j in range(m):
            p[j] += Fraction(d2[j] * w[j], m)
    cols = [walsh([p[j] * xi[j][ell] for j in range(m)]) for ell in range(copies)]
    return [dot(g[i], row) for i, row in enumerate(zip(*cols, strict=True))]


def dense(d, signs, xi, g):
    m = len(xi)
    q = [[Fraction(h((a + 1) % m, j), isqrt(m)) for j in range(m)] for a in range(m)]
    cols = list(zip(*q, strict=True))
    for i in range(m):
        for j in range(m):
            require(dot(cols[i], cols[j]) == (i == j), "orthogonality of toy Q")
    p = [[] for _ in range(m)]
    for d1, d2, d3 in signs:
        for i in range(m):
            v = [d3[a] * q[a][i] for a in range(m)]
            p[i].extend(d2[i] * dot(v, cols[j]) * d1[j] for j in range(m))
    b = [[h(i, j) * dot(g[i], xi[j]) for j in range(m)] for i in range(m)]
    return [[dot(row, col) for col in list(zip(*p, strict=True))[:d]] for row in b]


def shifts(xi, plane, support):
    m = len(xi)
    total = 0
    for ell in range(len(xi[0])):
        for t in range(2):
            entries = [xi[j][ell] * plane[j][t] if j in support else 0 for j in range(m)]
            y = walsh(entries)
            total += dot(y, y)
    energy = sum(dot(xi[j], xi[j]) * dot(plane[j], plane[j]) for j in support)
    require(total == m * energy, "Walsh energy in (13)")


def main():
    rng = Random(1829)

    def row(length):
        return [Fraction(rng.randint(-5, 5), 3) for _ in range(length)]

    applications = identities = 0
    for m in (4, 16):
        for copies in (1, 3):
            xi = [row(copies) for _ in range(m)]
            g = [row(copies) for _ in range(m)]
            plane = [row(2) for _ in range(m)]
            for mask in range(1 << min(8, m)):
                shifts(xi, plane, {j for j in range(m) if mask >> (j % 8) & 1})
                identities += 1
            for d in (1, m - 1, m, m + 1, 2 * m + 3):
                blocks = (d + m - 1) // m
                signs = [[[rng.choice((-1, 1)) for _ in range(m)] for _ in range(3)]
                         for _ in range(blocks)]
                a = dense(d, signs, xi, g)
                samples = [[int(i == j) for i in range(d)] for j in range(d)]
                samples.extend([row(d), [0] * d])
                for x in samples:
                    got = circuit(x, signs, xi, g)
                    require(got == [dot(v, x) for v in a], "pre-sign output in (2)")
                    applications += 1
    print(f"{applications} exact circuit comparisons and {identities} shift identities passed.")


if __name__ == "__main__":
    main()
