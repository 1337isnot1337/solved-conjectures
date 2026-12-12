"""Rational checks for affine.md on polynomial evaluation templates."""

from fractions import Fraction as F
from itertools import combinations
from math import prod


def positive_definite(a):
    """Successive Schur complements of the leading entry."""
    while a:
        t = a[0][0]
        if t <= 0:
            return False
        a = [[a[i][j] - a[i][0] * a[0][j] / t for j in range(1, len(a))]
             for i in range(1, len(a))]
    return True


def example(d, x, p, q):
    m = len(x)
    e = m - d - 1
    assert min(d, e) in (1, 2) and len(set(x)) == m
    assert min(p) > 0 and min(q) > 0 and len(p) == len(q) == m
    # W consists of monic degree-d polynomials evaluated at the nodes.
    g = [[a ** d] + [a ** j for j in range(d)] for a in x]
    idx = range(m)
    w = {s: [prod(a - x[j] for j in s) for a in x]
         for s in combinations(idx, d)}
    z = {t: [F(1, prod(x[i] - x[j] for j in t if j != i)) if i in t else 0
             for i in idx] for t in combinations(idx, d + 1)}
    for v in z.values():
        assert [sum(v[i] * g[i][j] for i in idx)
                for j in range(d + 1)] == [1] + [0] * d
        for u in w.values():
            assert sum(u[i] * v[i] for i in idx) == 1

    total = sum(p[i] * q[i] for i in idx)
    a, s = min((F(sum(p[i] * v[i] ** 2 for i in idx), total), k)
               for k, v in w.items())
    b, t = min((sum(q[i] * v[i] ** 2 for i in idx), k) for k, v in z.items())
    assert 0 < a * b < 1
    scale = (a + 1 / b) / 2

    def works(chosen, alpha):
        # Divide row i by sqrt(q_i) and give it probability p_i*q_i/total.
        coeff = [F(int(i in chosen), q[i]) - alpha * p[i] / total for i in idx]
        delta = [[sum(coeff[i] * g[i][j] * g[i][k] for i in idx)
                  for k in range(d + 1)] for j in range(d + 1)]
        delta[0][0] += (alpha - (len(chosen) == d + 1)) * scale
        return positive_definite(delta)

    alpha = F(1, 2)
    for _ in range(64):
        if works(s, alpha) and works(t, alpha):
            break
        alpha /= 2
    else:
        raise AssertionError("No common scale found at tested masses")
    print(f"d={d}, e={e}, normalized product {a * b}, both strict at mass {alpha}")


if __name__ == "__main__":
    for d, e in ((1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (2, 4), (4, 2)):
        m = d + e + 1
        example(d, list(range(m)), [1] * m, [1] * m)
        example(d, [i * i + i - 3 for i in range(m)],
                list(range(1, m + 1)), [m + 2 - i for i in range(m)])
