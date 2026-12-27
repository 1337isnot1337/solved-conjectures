#!/usr/bin/env python3
"""Finite checks for PROOF.md. Standard library only. They are not part of the proof.

Elements of D = F_2[t] are integers whose bits are the coefficients. Forms in the variables
a_{ij} are dictionaries from sorted tuples of variables to elements of D."""
from itertools import product

if not __debug__:
    raise SystemExit("the checks use assert statements, so run this program without -O")


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def power(a, n):
    r = 1
    for _ in range(n):
        r = mul(r, a)
    return r


def times(u, v):
    out = {}
    for x, c in u.items():
        for y, d in v.items():
            z = tuple(sorted(x + y))
            e = out.get(z, 0) ^ mul(c, d)
            if e:
                out[z] = e
            else:
                out.pop(z, None)
    return out


class Example:
    """The ring S/I of Section 1 with D = F_2[t]."""

    def __init__(self, lengths, k):
        self.lengths, self.m, self.k = lengths, len(lengths), k
        self.g = self.m - 1
        self.L = sum(lengths)
        assert self.L == 3 * self.g and k >= self.m
        h = [1]                                    # (X + X^2)^g over F_2
        for _ in range(self.g):
            h = [(h[i - 1] if 0 < i <= len(h) else 0) ^ (h[i - 2] if 2 <= i <= len(h) + 1 else 0)
                 for i in range(len(h) + 2)]
        self.h = h + [0] * (self.L + 1 - len(h))
        assert self.h[self.g] == 1
        self.c = [[] for _ in range(self.L + 1)]
        for j in product(*(range(n + 1) for n in lengths)):
            self.c[sum(j)].append(tuple(enumerate(j)))

    def classify(self, u):
        """None if the class of the form u of degree m is not torsion, else its value modulo t^k."""
        rest, value = dict(u), 0
        for l, monomials in enumerate(self.c):
            tau = rest.get(monomials[0], 0)
            for z in monomials:
                if rest.pop(z, 0) != tau:
                    return None
            value ^= mul(tau, self.h[l])
        return None if rest else value & ((1 << self.k) - 1)


def pairs(ex, A, B, size):
    """All products uv with coefficients below size. Returns the number of pairs,
    the number with torsion class, and the classes modulo t^k that occur."""
    total = torsion = 0
    seen = set()
    for p in product(range(size), repeat=len(A)):
        u = {z: c for z, c in zip(A, p) if c}
        for q in product(range(size), repeat=len(B)):
            v = {z: c for z, c in zip(B, q) if c}
            if not u or not v:
                continue
            total += 1
            value = ex.classify(times(u, v))
            if value is not None:
                torsion += 1
                seen.add(value)
                assert value % (1 << ex.g) == 0, (u, v, value)
    return total, torsion, sorted(seen)


def block(ex, indices):
    return [tuple(zip(indices, j)) for j in product(*(range(ex.lengths[i] + 1) for i in indices))]


if __name__ == "__main__":
    ex = Example((1, 2), 2)
    print("m=2, h =", ex.h)
    print("  a in A_1, b in A_2, deg_t < 3:", pairs(ex, block(ex, [0]), block(ex, [1]), 8))
    linear = [((0, 0),), ((0, 1),), ((1, 0),), ((1, 1),), ((1, 2),)]
    print("  all linear forms over F_2:    ", pairs(ex, linear, linear, 2))
    # The product of the two polynomials is w(X+X^2): coefficients 0, 1, 1, 0.
    f1f2 = []
    for l in range(4):
        u = {}
        for i in range(2):
            if 0 <= l - i <= 2:
                u[((0, i), (1, l - i))] = 1
        f1f2.append(ex.classify(u))
    print("  coefficients of f_1 f_2 in Dw:", f1f2)
    assert f1f2 == [0, 1, 1, 0]
    ex = Example((2, 2, 2), 3)
    print("m=3, h =", ex.h)
    print("  A_1 times A_2 A_3 over F_2:   ", pairs(ex, block(ex, [0]), block(ex, [1, 2]), 2))
    # Values of the homogenised polynomials at coprime points of D^2.
    for ex in (Example((1, 2), 2), Example((2, 2, 2), 3), Example((1, 2, 3), 4),
               Example((1, 1, 2, 5), 5)):
        for s, r in product(range(16), repeat=2):
            if s == r == 0:
                continue
            u = {(): 1}
            for i, n in enumerate(ex.lengths):
                u = times(u, {((i, j),): mul(power(s, n - j), power(r, j)) for j in range(n + 1)
                              if mul(power(s, n - j), power(r, j))})
            value = ex.classify(u)
            assert value is not None and value % (1 << ex.g) == 0
    print("values at all points of size below 16 are divisible by t^(m-1)")
