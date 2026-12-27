"""Optional exact check of the inequalities in PROOF.md for the first indices. Standard library only.

Points p_n = rho_n (1, t_n, t_n^2, t_n^3); K consists of the sums e_I over sets I of at most two indices.
A functional is a cubic polynomial f, with f applied to (1, t, t^2, t^3) equal to f(t).
"""
from fractions import Fraction as Q
from itertools import combinations

N = 7


def data(n):
    return -Q(1, 2**n), Q(1, 2 ** (n + 1)), Q(1, 2 ** (3 * n + 5))  # t, gamma, beta


rho = {1: data(1)[2]}
for n in range(1, N):
    rho[n + 1] = rho[n] * data(n)[2] / 4


def functional(I):
    if not I:
        return lambda t: -(t**3)
    tn, gn, _ = data(I[0])
    square = lambda t: (t - tn) ** 2 - gn**2 / 2
    if len(I) == 1:
        return lambda t: -t * square(t)
    tm, gm, _ = data(I[1])
    return lambda t: (tm - gm / 2 - t) * square(t)


def vector(I):
    return [sum((rho[j] * data(j)[0] ** i for j in I), Q(0)) for i in range(4)]


sets = [I for r in range(3) for I in combinations(range(1, N + 1), r)]
least, pairs = None, 0
for I in sets:
    f = functional(I)
    value = lambda J: sum((rho[j] * f(data(j)[0]) for j in J), Q(0))
    if f(Q(-2)) < 2:
        raise SystemExit(f"FAILED: f(-2) for {I}")
    for J in sets:
        if value(J) + value(I) > 2:
            raise SystemExit(f"FAILED: size of the values for {I}, {J}")
        if I != J:
            phi, dist = value(J) - value(I), sum((a - b) ** 2 for a, b in zip(vector(I), vector(J)))
            if not phi > 0 or 16 * phi < dist:
                raise SystemExit(f"FAILED: supporting inequality for {I}, {J}")
            least, pairs = min(least or phi / dist, phi / dist), pairs + 1
for n in range(1, N + 1):
    if not functional((n,))(data(n)[0]) < 0:
        raise SystemExit(f"FAILED: p_{n} is not cut off")
print(f"ok: {pairs} ordered pairs, least ratio phi/|q-e|^2 = {float(least):.3g} (needed: 1/16)")
