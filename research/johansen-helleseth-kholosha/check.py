#!/usr/bin/env python3
"""Exact finite checks of the rotation lemma and the joint trace/norm theorem."""

from collections import Counter
from functools import reduce
from math import gcd
from operator import xor


def field(n, modulus):
    """Use the full cycle of X modulo the indicated binary polynomial."""
    order = (1 << n) - 1
    powers = []
    x = 1
    for _ in range(order):
        powers.append(x)
        x <<= 1
        if x > order:
            x ^= modulus
    assert x == 1 and set(powers) == set(range(1, order + 1))
    log = {x: i for i, x in enumerate(powers)}
    powers *= 2

    def mul(x, y):
        return powers[log[x] + log[y]] if x and y else 0

    return powers, mul


def polynomial(weights, mul):
    """Matrix trace as a tuple of coefficients, lowest power first."""
    a, b, c, d = [1], [0], [0], [1]
    for weight in weights:
        a, b, c, d = (
            [mul(weight, x) ^ y for x, y in zip(c + [0, 0], [0] + a)],
            [mul(weight, x) ^ y for x, y in zip(d + [0, 0], [0] + b)],
            a, b,
        )
    return tuple(x ^ y for x, y in zip(a, d + [0]))


def check(m, degree, modulus):
    q = 1 << degree
    order = q**m - 1
    powers, mul = field(m * degree, modulus)
    # A complete orbit contributes its size to each histogram. An orbit may
    # have length less than m, in which case we still use m matrix factors.
    seen = set()
    orbits = []
    for i in range(order):
        if i in seen:
            continue
        indices = [i * q**j % order for j in range(m)]
        orbit = set(indices)
        seen.update(orbit)
        norm = powers[sum(indices) % order]
        reciprocal = reduce(xor, (powers[-j % order] for j in indices))
        orbits.append(([powers[j] for j in indices], len(orbit), norm, reciprocal))

    units = [s for s in range(1, m) if gcd(s, m) == 1]
    for s in units:
        spectral = Counter()
        joint = Counter()
        for values, count, norm, reciprocal in orbits:
            z = [values[i * s % m] for i in range(m)]
            spectral[polynomial(z, mul), norm] += count
            edges = [mul(x, y) for x, y in zip(z, z[1:] + z[:1])]
            first = reduce(xor, edges)
            joint[first, reciprocal, norm] += count
            p = polynomial(edges, mul)
            assert p[m - 2] == first and p[m] == 1
            if m % 2:
                assert p[1] == mul(norm, reciprocal)
            else:
                assert p[0] == 0
        if s == 1:
            baseline = spectral, joint
        assert (spectral, joint) == baseline, (q, m, s)
        assert spectral.total() == joint.total() == order
    print(f"q={q} m={m}  {len(units)} generators, {order} nonzero elements, "
          f"{len(spectral)} spectral and {len(joint)} joint fibres")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for case in [(5, 1, 37), (8, 1, 285), (9, 1, 529), (5, 2, 1033),
                 (12, 1, 4179), (7, 2, 16427), (5, 3, 32771), (8, 2, 65581)]:
        check(*case)
