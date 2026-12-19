"""Exact examples for line-sums.md. Run with Python 3, no dependencies."""

from fractions import Fraction as F
from itertools import combinations as choose


def determinant(a):
    if not a:
        return 1
    return sum(
        (-1) ** j * x * determinant([r[:j] + r[j + 1:] for r in a[1:]])
        for j, x in enumerate(a[0])
    )


def transpose(a):
    return list(zip(*a))


def outer_sum(columns, coefficients):
    return [[sum(a * x * y for a, x, y in zip(coefficients, u, v))
             for u in transpose(columns)] for v in transpose(columns)]


def sign(gap):
    """-1 for failure, 0 for semidefinite singular, 1 for definite."""
    r = len(gap)
    for k in range(1, r + 1):
        for idx in choose(range(r), k):
            minor = determinant([[gap[i][j] for i in idx] for j in idx])
            if minor < 0:
                return -1
    return int(minor > 0)


def gap(columns, weights, selected):
    return outer_sum(columns, [int(i in selected) - t for i, t in enumerate(weights)])


def endpoint(columns, weights):
    """Largest s in the full mode for a plane with shared first coordinate."""
    choices = {}
    for selected in choose(range(len(columns)), 2):
        (p, q), (_, r) = gap(columns, weights, selected)
        if r > 0 or (r == q == 0):
            choices[selected] = (p - (q * q / r if r else 0)) / (1 - sum(weights))
    s = max(choices.values())
    assert s > 0
    return s


def choices(columns, weights, s, size):
    a = sum(weights)
    for idx in choose(range(len(columns)), size):
        g = gap(columns, weights, idx)
        g[0][0] += s * (a - (size == 2))
        if sign(g) >= 0:
            yield idx


def null_columns(g):
    """Three free variables for a 3 by 6 matrix. Columns 0,2,3 form a basis."""
    basis = [0, 2, 3]
    b = [g[i] for i in basis]
    d = determinant(b)
    assert d
    rows = []
    for j in (1, 4, 5):
        row = [F(0)] * 6
        row[j] = 1
        for k, i in enumerate(basis):
            row[i] = -F(determinant(b[:k] + [g[j]] + b[k + 1:]), d)
        assert all(sum(a * x for a, x in zip(row, v)) == 0 for v in transpose(g))
        rows.append(row)
    return transpose(rows)


def test(x, y, t, tie):
    assert sum(t) == 1 and min(t) > 0
    g = [(p, q, 0) for p, q in x] + [(p, 0, q) for p, q in y]
    h = null_columns(g)
    bases = {}
    for idx in choose(range(6), 3):
        b = determinant([g[i] for i in idx])
        c = determinant([h[i] for i in range(6) if i not in idx])
        assert bool(b) == bool(c)
        if not b:
            continue
        bases[idx] = sign(gap(g, t, idx))
        dual = outer_sum(h, [(int(i not in idx) - a) / (a * (1 - a))
                             for i, a in enumerate(t)])
        assert bases[idx] == sign(dual)
    assert max(bases.values()) == (0 if tie else 1)
    s = endpoint(x, t[:3])
    if tie:
        assert set(bases.values()) == {0}
        assert s == endpoint(y, t[3:]) == F(3, 4)
    paired = [0, 0]
    for k in (1, 2):
        left = list(choices(x, t[:3], s, k))
        right = list(choices(y, t[3:], s, 3 - k))
        assert left
        for a in left:
            for b in right:
                combined = a + tuple(3 + i for i in b)
                assert bases[combined] >= 0
                paired[k - 1] += 1
    assert sum(paired)
    if tie:
        assert min(paired) > 0
    print(f"s = {s}, {len(bases)} bases, {paired} complementary choices, tie = {tie}")


if __name__ == "__main__":
    repeated = [(0, 1), (0, -1), (1, -1)]
    left = [(0, 1), (3, 5), (1, -1)]
    right = [(0, 1), (2, -3), (1, 2)]
    test(repeated, repeated, [F(1, k) for k in (12, 6, 4, 5, 20, 4)], True)
    for masses in ((1, 1, 1, 1, 1, 1), (5, 3, 7, 1, 2, 1), (9, 2, 1, 7, 15, 6)):
        weights = [F(k, sum(masses)) for k in masses]
        test(left, right, weights, False)
        test(right, left, weights[3:] + weights[:3], False)
