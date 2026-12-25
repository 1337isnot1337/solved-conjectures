"""Exact finite checks for the partial-coloring and correlation arguments."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def plane():
    return sorted({a | b | (1 << ((i ^ j) - 1))
                   for i, a in enumerate([1 << v for v in range(7)], 1)
                   for j, b in enumerate([1 << v for v in range(7)], 1) if i < j})


def signed(positive, negative, edges):
    return [0 if e & negative else 1 << (e & positive).bit_count() for e in edges]


def moments(edges):
    # A state records the positive and negative revealed sets as bit masks.
    rows = {}
    for state in product((-1, 0, 1), repeat=7):
        pos, neg = (sum(1 << i for i, s in enumerate(state) if s == sign)
                    for sign in (1, -1))
        p, q = signed(pos, neg, edges), signed(neg, pos, edges)
        g = sum(x * y for e, x in zip(edges, p) for f, y in zip(edges, q)
                if (e & f).bit_count() == 1)
        rows[pos, neg] = sum(p), sum(q), g
    transitions = 0
    for (pos, neg), (u, v, g) in rows.items():
        free = [1 << j for j in range(7) if not (pos | neg) & (1 << j)]
        next_g = 0
        for bit in free:
            up, vp, gp = rows[pos | bit, neg]
            um, vm, gm = rows[pos, neg | bit]
            a = sum(x for x, e in zip(signed(pos, neg, edges), edges) if bit & e)
            b = sum(y for y, e in zip(signed(neg, pos, edges), edges) if bit & e)
            assert (up, vp, um, vm) == (u + a, v - b, u - a, v + b)
            assert up * vp + um * vm == 2 * (u * v - a * b)
            assert (up * vp - um * vm) ** 2 == 4 * (v * a - u * b) ** 2
            next_g += gp + gm
            transitions += 1
        if free:
            assert next_g == 2 * (len(free) - 1) * g
    return rows, transitions


def fourier(rows, edges):
    # Each exposed mask has probability 1/128 at T = 1/2.
    exact, capped = [[Q(0)] * 8 for _ in range(2)]
    for mask in range(128):
        sub = [v for v in range(128) if v & mask == v]
        for subset in sub:
            signs = [(-1) ** (v & subset).bit_count() for v in sub]
            val = [rows[v, mask ^ v][0] for v in sub]
            for coeff, limit in ((exact, 1000), (capped, 2 * len(edges))):
                numerator = sum(s * min(x, limit) for s, x in zip(signs, val))
                coeff[subset.bit_count()] += Q(numerator, len(sub) * len(edges)) ** 2 / 128
    for j, c in enumerate(exact):
        assert c == Q(sum(comb((e & f).bit_count(), j) for e in edges for f in edges),
                      2**j * len(edges)**2)
    z = Q(1, 128)
    for coeff in (exact, capped):
        def value(y):
            return sum(c * y**j for j, c in enumerate(coeff))
        assert value(z) <= 3 * value(0) - 3 * value(-z) + value(-2*z) + 6*z**3 * value(1)


def stopping():
    # Stop before a new squared coefficient would take the sum above one.
    # A small depth and a sign-dependent rule exercise both decisions.
    total = [Q(0), Q(0)]
    cut = 0
    for path in product((-1, 1), repeat=6):
        w = p = r = Q(1)
        q = Q(0)
        for j, sign in enumerate(path):
            a = Q(1, 4) if not j or path[j-1] == 1 else Q(3, 4)
            if q + a*a > 1:
                cut += 1
                break
            q += a*a
            w *= 1 + sign*a
            p *= 1 + a*a
            r *= 1 + 6*a*a + a**4
        total[0] += w**2 / p
        total[1] += w**4 / r
    assert total == [64, 64] and 0 < cut < 64


def margins():
    eta, delta, h, rho = [Q(1, 10**i) for i in (150, 70, 11, 44)]
    assert delta**2 + 81*12*eta/delta <= Q(1, 10**75)
    assert Q(1, 10**75) + 3*delta <= 5*delta
    assert 85*delta/h**2 + 13*eta/delta < rho
    assert 12*h + 21*h/2 < Q(1, 10**8)
    # e < 11/4. Use rational upper bounds for the square-root terms.
    e = Q(11, 4)
    assert e**7 * rho < Q(1, 10**38)
    assert 2 * (Q(1, 10**8) + Q(1, 10**19)) < Q(1, 10**7)
    A, B = 10**5, 10**14
    D = Q(4, 10**14)
    assert (D - e/B)**2 >= e * rho and D > e/B
    assert e + B**2*rho < 3
    assert Q(1, 10**7) + e**7/A**2 + 2*A*D < Q(3, 10**7)
    z, t = Q(1, 128), Q(1, 256)
    gap = t**2 / (1 - t)
    error = 18*z**3 + 4*(2*eta + 2*D) + Q(3, 10**7)
    assert error < Q(9, 10**6) < Q(15, 10**6) < gap


if __name__ == "__main__":
    fano = plane()
    assert len(fano) == 7 and all((a & b).bit_count() == 1 for a, b in combinations(fano, 2))
    count = 0
    for family in (fano, [7, 14, 28, 56, 112]):
        table, steps = moments(family)
        fourier(table, family)
        count += steps
    stopping()
    margins()
    print(f"Passed {count} sign transitions, two Fourier tables, stopping and margins.")
