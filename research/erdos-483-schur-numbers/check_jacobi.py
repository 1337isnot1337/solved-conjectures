"""Compare the normalized Jacobi-sum formula with exact direct triple counts."""

from cmath import exp, pi
from fractions import Fraction

# Check the normalization against literal counts, including repeats.
for p, g in [(7, 3), (11, 2), (17, 3), (31, 3)]:
    seq = [pow(g, i, p) for i in range(p - 1)]
    assert len(set(seq)) == p - 1
    n = p - 1
    idx = {v: i for i, v in enumerate(seq)}
    A = {v for v in seq if p < 3 * v < 2 * p}
    B = {1, g, pow(g, 2, p)}
    F = {v: Fraction(sum(v * pow(b, -1, p) % p in A for b in B), len(B)) for v in seq}
    F[0] = Fraction(0)
    direct = sum(F[x] * F[y] * F[(x + y) % p] for x in seq for y in seq) / (n * n)
    w = exp(2j * pi / n)
    coeff = [sum(float(F[v]) * w ** (-i * idx[v]) for v in seq) / n for i in range(n)]
    fourier = 0j
    for i in range(n):
        for j in range(n):
            jacobi = sum(
                w ** ((i * idx[u] + j * idx[(1 - u) % p]) % n) for u in seq if u != 1
            )
            fourier += coeff[i] * coeff[j] * coeff[-(i + j) % n] * jacobi / n
    assert abs(fourier - float(direct)) < 1e-10
    print(p, direct, "agrees")
