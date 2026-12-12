"""Integer and rational diagnostics for simultaneous collision weights."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def counts(rows):
    weights = Counter()
    for choices in product(*rows):
        weights[tuple(choices.count(i) for i in range(len(rows)))] += 1
    return weights


def collision(x):
    return [comb(v, 2) for v in x]


def check_matrix(rows, degree):
    n = len(rows)
    cases = counts(rows)
    total = degree**n
    assert sum(cases.values()) == total
    for i in range(n):
        assert sum(x[i] * w for x, w in cases.items()) == total
        for j in range(n):
            if i == j:
                continue
            # L at time zero from the count distribution and from the pencil.
            c = sum((x[i] - 1) * comb(x[j], 2) * w for x, w in cases.items())
            trace = sum(F(r.count(i) * r.count(j) * (r.count(j) - degree),
                          degree**3) for r in rows)
            assert F(c, total) == trace <= 0
    return cases


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def check_cycle(n):
    cases = check_matrix(cycle(n), 2)
    coeff = Counter()
    for x, w in cases.items():
        coeff[sum(collision(x))] += F(w * w * prod(map(factorial, x)), 4)
    assert coeff[0] == 1 and coeff[1] == comb(n, 2)
    for m in range(1, n // 2 + 1):
        assert coeff[m] == 2**(m - 1) * comb(n, 2*m)
    assert coeff[2] > F(3, 2) * comb(n, 4)
    return len(cases)


def disconnected():
    rows = cycle(4) + [(4, 5), (4, 5), (6, 6)]
    cases = check_matrix(rows, 2)
    for z in [F(1), F(3, 5), F(1, 11)]:
        w = {x: a * z**sum(collision(x)) for x, a in cases.items()}
        for i in range(len(rows)):
            assert sum(a * (x[i] - 1) for x, a in w.items()) == 0
        for block in [range(4), (4, 5), (6,)]:
            for i in range(len(rows)):
                assert sum(a * (x[i] - 1) * sum(collision(x)[j] for j in block)
                           for x, a in w.items()) == 0


if __name__ == "__main__":
    check_matrix([(0, 0, 1, 2), (0, 1, 1, 3),
                  (0, 2, 2, 3), (1, 2, 3, 3)], 4)
    disconnected()
    print("Mixed weights, three blocks and three tilts checked")
    print("Cycle support sizes", [check_cycle(n) for n in range(4, 11)])
