#!/usr/bin/env python3
"""Exact checks for the defect-curve lemma (Erdős Problem 655, general-position form).

A finite planar set X is admissible if no circle centred at a point of X passes
through three other points of X. Let D be the number of distinct distances and
q = 2D - (n - 1) the defect. The lemma says that

    Phi(x) = e_{q+1}(pi_1(x), ..., pi_{q+1}(x)),
    pi_k(x) = 2 * sum_{delta} delta^(2k) - sum_{y in X} |x - y|^(2k),

with e_{q+1} written in power sums by Newton's identities, has degree 2q + 2 and
top form (-1)^(q+1) * binom(n+q, q+1) * |x|^(2q+2), and vanishes at every point of X.

Part 1 checks the vanishing at the points of X for random rational sets that are
symmetric in a line (these have many repeated distances) using Fraction arithmetic.
Part 2 expands Phi as a polynomial for five small sets and checks its degree, its
top form and its vanishing on X with sympy. Needs Python 3.9+ and sympy.
"""
from fractions import Fraction
from math import comb
import random
import sys

import sympy as sp


def newton_e(power_sums, k):
    """e_k from p_1, ..., p_k by Newton's identities: m e_m = sum_i (-1)^(i-1) e_{m-i} p_i."""
    e = [1]
    for m in range(1, k + 1):
        acc = 0
        for i in range(1, m + 1):
            acc += (-1) ** (i - 1) * e[m - i] * power_sums[i - 1]
        e.append(acc / m)
    return e[k]


def squared_distances(points):
    n = len(points)
    return {(i, j): (points[i][0] - points[j][0]) ** 2 + (points[i][1] - points[j][1]) ** 2
            for i in range(n) for j in range(n) if i != j}


def admissible(n, d2):
    for i in range(n):
        seen = {}
        for j in range(n):
            if j != i:
                seen[d2[i, j]] = seen.get(d2[i, j], 0) + 1
        if max(seen.values()) > 2:
            return False
    return True


def check_rational(points):
    """Phi vanishes at each point of X; exact Fraction arithmetic. Returns (n, D, q)."""
    n = len(points)
    d2 = squared_distances(points)
    assert admissible(n, d2)
    delta2 = set(d2.values())
    D = len(delta2)
    q = 2 * D - (n - 1)
    assert q >= 0
    s = [2 * sum(v ** k for v in delta2) for k in range(1, q + 2)]
    for i in range(n):
        p = [s[k - 1] - sum(d2[i, j] ** k for j in range(n) if j != i) for k in range(1, q + 2)]
        # p_1, ..., p_{q+1} are the power sums of the q missing squared distances
        assert newton_e([Fraction(v) for v in p], q + 1) == 0
    return n, D, q


def check_symbolic(points):
    """Expand Phi in (u, v): degree, top form and vanishing on X. Returns (n, D, q)."""
    n = len(points)
    d2 = {key: sp.expand(val) for key, val in squared_distances(points).items()}
    assert admissible(n, d2)
    delta2 = set(d2.values())
    D = len(delta2)
    q = 2 * D - (n - 1)
    u, v = sp.symbols('u v')
    pis = []
    for k in range(1, q + 2):
        pk = 2 * sum(val ** k for val in delta2)
        pk -= sum(((u - px) ** 2 + (v - py) ** 2) ** k for px, py in points)
        pis.append(sp.expand(pk))
    phi = sp.Poly(sp.expand(newton_e(pis, q + 1)), u, v)
    assert phi.total_degree() == 2 * q + 2
    top = sum(c * u ** a * v ** b for (a, b), c in phi.terms() if a + b == 2 * q + 2)
    expect = (-1) ** (q + 1) * comb(n + q, q + 1) * (u ** 2 + v ** 2) ** (q + 1)
    assert sp.expand(top - expect) == 0
    for px, py in points:
        assert sp.expand(phi.as_expr().subs({u: px, v: py})) == 0
    return n, D, q


def mirror_set(rng, pairs, on_axis):
    """Rational set symmetric in the y-axis: `pairs` mirror pairs and `on_axis` axis points."""
    pts = []
    while len(pts) < 2 * pairs:
        a = Fraction(rng.randint(1, 40), rng.randint(1, 9))
        b = Fraction(rng.randint(-40, 40), rng.randint(1, 9))
        if (a, b) not in pts:
            pts += [(a, b), (-a, b)]
    while len(pts) < 2 * pairs + on_axis:
        c = (Fraction(0), Fraction(rng.randint(-60, 60), rng.randint(1, 11)))
        if c not in pts:
            pts.append(c)
    return pts


def main():
    rows = []
    rng = random.Random(655)
    found = 0
    while found < 12:
        pts = mirror_set(rng, rng.randint(1, 2), rng.randint(1, 2))
        if not admissible(len(pts), squared_distances(pts)):
            continue
        rows.append(('rational mirror set',) + check_rational(pts))
        found += 1

    r = sp.Rational
    root3 = sp.sqrt(3)
    cases = {
        'square': [(r(1), r(0)), (r(0), r(1)), (r(-1), r(0)), (r(0), r(-1))],
        'regular hexagon': [(r(1), r(0)), (r(1, 2), root3 / 2), (r(-1, 2), root3 / 2),
                            (r(-1), r(0)), (r(-1, 2), -root3 / 2), (r(1, 2), -root3 / 2)],
        'equilateral triangle': [(r(1), r(0)), (r(-1, 2), root3 / 2), (r(-1, 2), -root3 / 2)],
        'isosceles triangle': [(r(0), r(3)), (r(-1), r(0)), (r(1), r(0))],
        'kite': [(r(0), r(3)), (r(-1), r(0)), (r(1), r(0)), (r(0), r(-1, 2))],
    }
    for label, pts in cases.items():
        rows.append((label + ' (polynomial)',) + check_symbolic(pts))

    for row in rows:
        print('%-36s n=%d D=%d q=%d  ok' % row)
    print('all checks passed:', len(rows))


if __name__ == '__main__':
    sys.exit(main())
