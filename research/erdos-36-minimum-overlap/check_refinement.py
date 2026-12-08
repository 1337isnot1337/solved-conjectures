#!/usr/bin/env python3
"""Exact finite checks for the signed overlap of a cell-mean-preserving refinement."""

from fractions import Fraction as Q
from random import Random


def overlap_grid(values, q):
    """Both colors are zero outside the array. One fine interval has length 1/q."""
    limit = len(values) + q
    return {
        h: sum((v * (1 - values[i + h]) for i, v in enumerate(values)
                if 0 <= i + h < len(values)), Q(0)) / q
        for h in range(-limit, limit + 1)
    }


def area(grid, k, q):
    """Exact trapezoids: overlap is affine between successive fine-grid lags."""
    return sum((grid[h] + grid[h + 1] for h in range(k * q, (k + 1) * q)), Q(0)) / (2 * q)


def upper_triangle(left, right):
    """Integral of left(u) right(v) over 0 < u < v < 1, including half-diagonal bins."""
    q = len(left)
    return sum(x * (sum(right[p + 1:]) + right[p] / 2) for p, x in enumerate(left)) / q**2


def B_at(a, d, k):
    return sum((d[i] * (1 - a[i + k]) + a[i] * d[i + k]
                for i in range(len(a)) if 0 <= i + k < len(a)), Q(0))


def check(cells, parity=None):
    n, q = len(cells), len(cells[0])
    assert all(len(row) == q and all(Q(0) <= v <= Q(1) for v in row) for row in cells)
    a = [sum(row, Q(0)) / q for row in cells]
    e = [[v - mean for v in row] for row, mean in zip(cells, a)]
    m = [sum((2 * p + 1) * x for p, x in enumerate(row)) / (2 * q**2) for row in e]
    triangle = [[upper_triangle(left, right) for right in e] for left in e]
    assert all(triangle[i][j] == -triangle[j][i] for i in range(n) for j in range(n))

    flat = [v for row in cells for v in row]
    fine = overlap_grid(flat, q)
    coarse = overlap_grid(a, 1)
    replica = overlap_grid([v for v in a for _ in range(q)], q)
    local_flip = overlap_grid([v for row in cells for v in reversed(row)], q)
    whole_flip = overlap_grid(flat[::-1], q)
    for h, value in replica.items():
        k, r = divmod(h, q)
        assert value == ((q - r) * coarse.get(k, 0) + r * coarse.get(k + 1, 0)) / q
        assert whole_flip[h] == fine[-h]

    B, W = {}, {}
    for k in range(-n - 1, n + 2):
        pairs = [(i, i + k) for i in range(n) if 0 <= i + k < n]
        B[k] = B_at(a, m, k)
        W[k] = sum((triangle[i][j] for i, j in pairs), Q(0))
        aligned = -sum((x * y for i, j in pairs for x, y in zip(e[i], e[j])), Q(0)) / q
        assert fine[k * q] - coarse[k] == aligned
        assert local_flip[k * q] == fine[k * q]

    delta = {}
    for k in range(-n - 1, n + 1):
        old_area = area(coarse, k, 1)
        delta[k] = area(fine, k, q) - old_area
        assert delta[k] == B[k + 1] - B[k] + W[k + 1] - W[k]
        assert area(local_flip, k, q) - old_area == -delta[k]
    assert all(W[-k] == -v for k, v in W.items())
    assert sum(delta.values()) == 0
    if parity in ('odd', 'even'):
        assert all(v == 0 for v in W.values())
    if parity == 'even':
        assert all(v == 0 for v in m) and all(v == 0 for v in delta.values())
    return max(coarse.values()), max(fine.values()), m, W, delta


def random_cells(rng, n, q, parity):
    cells = []
    for _ in range(n):
        a = Q(rng.randrange(9), 8)
        raw = [Q(rng.randrange(-6, 7)) for _ in range(q)]
        if parity == 'odd':
            raw = [x - y for x, y in zip(raw, reversed(raw))]
        if parity == 'even':
            raw = [x + y for x, y in zip(raw, reversed(raw))]
        mean = sum(raw) / q
        centered = [x - mean for x in raw]
        scale = min(a, 1 - a) / (max(map(abs, centered)) or 1)
        cells.append([a + scale * x for x in centered])
    return cells


def six_cell_distinction():
    a = [Q(x, 3) for x in (0, 2, 2, 3, 2, 0)]
    free = [i for i, x in enumerate(a) if 0 < x < 1]
    assert free == [1, 2, 4] and sum(a) == 3
    coarse = overlap_grid(a, 1)
    old = max(coarse.values())
    contacts = [k for k, value in coarse.items() if value == old]
    plateaus = [k for k in contacts if k + 1 in contacts]
    assert old == Q(11, 9) and contacts == [-3, -2, -1, 1, 2]
    assert plateaus == [-3, -2, 1]

    # Each of the three free pairs is alone at an active lag. For one common
    # waveform, strict improvement there forces all three amplitudes to agree in sign.
    pairs = [[(i, i + k) for i in free if i + k in free] for k in (-1, -2, -3)]
    assert pairs == [[(2, 1)], [(4, 2)], [(4, 1)]]
    basis = [[int(i == j) for i in range(len(a))] for j in free]
    rows = [tuple(3 * (B_at(a, d, k) - B_at(a, d, k + 1)) for d in basis) for k in plateaus]
    # The first and last rows of -3 U cannot both be positive on a common-sign vector.
    assert rows == [(-1, -5, 0), (-2, 1, 1), (1, 1, 4)]

    p = [0, -2, -1, 0, 1, 0]
    s = [0, 1, 1, 0, 3, 0]
    cells = [[v + Q(t, 27) for t in (-x, -y, y, x)] for v, x, y in zip(a, p, s)]
    _, new, m, _, delta = check(cells, 'odd')
    assert [432 * m[i] for i in free] == [-5, -2, 6]
    assert [1296 * delta[k] for k in plateaus] == [-15, -14, -17]
    fine = overlap_grid([v for row in cells for v in row], 4)
    peaks = [h for h, value in fine.items() if value == new]
    assert new == Q(1781, 1458) and old - new == Q(1, 1458) and peaks == [-12, 7]
    print(f'Six-cell example: peak {old} -> {new} at signed quarter-grid indices {peaks}')


def twelve_cell_asymmetry():
    a = [Q(int(x), 2) for x in '001021102122']
    free = [i for i, x in enumerate(a) if 0 < x < 1]
    coarse = overlap_grid(a, 1)
    old = max(coarse.values())
    assert free == [2, 5, 6, 9] and sum(a) == 6
    assert old == Q(7, 2) and [k for k, v in coarse.items() if v == old] == [-4, -3]
    for j in free:
        basis = [int(i == j) for i in range(len(a))]
        assert B_at(a, basis, -3) == B_at(a, basis, -4)

    direction = {2: (1, 2, -3), 5: (-1, 0, 1), 6: (2, 0, -2), 9: (0, 4, -4)}
    t = Q(1, 8)
    cells = [[v + t * z for z in direction.get(i, (0, 0, 0))] for i, v in enumerate(a)]
    assert [sum(row) / 3 for row in cells] == a
    _, new, _, _, delta = check(cells)
    z = [entry for i in range(len(a)) for entry in direction.get(i, (0, 0, 0))]
    auto = [sum(v * z[i + k] for i, v in enumerate(z) if 0 <= i + k < len(z))
            for k in range(-12, -8)]
    assert auto == [4, 1, 4, 4]
    fine = overlap_grid([v for row in cells for v in row], 3)
    assert [fine[k] for k in range(-12, -8)] == [old - t**2 * q / 3 for q in auto]
    assert delta[-4] == -t**2
    assert new == Q(671, 192) and [k for k, v in fine.items() if v == new] == [-11]
    print(f'Twelve-cell asymmetric split: peak {old} -> {new}, decrease {old - new}.')


def main():
    example = [[Q(1, 2), Q(5, 6)], [Q(1, 6), Q(1, 2)]]
    old, new, _, _, delta = check(example, 'odd')
    assert (old, new, delta[0]) == (Q(4, 9), Q(31, 72), -Q(1, 36))
    print(f'Two-cell example: peak {old} -> {new}, plateau area change {delta[0]}')

    # Both moments vanish. Here the entire plateau-area change comes from W_1.
    skew = [[Q(2, 3) + Q(t, 12) for t in (1, -3, 3, -1)],
            [Q(1, 3) + Q(t, 12) for t in (1, -1, -1, 1)]]
    _, _, m, W, delta = check(skew)
    assert m == [0, 0] and delta[0] == W[1] == Q(1, 1152)
    print(f'Zero-moment example: plateau area changes {delta[0]} and {-delta[0]} under cell reflection')

    six_cell_distinction()
    twelve_cell_asymmetry()

    rng = Random(36)
    count = 0
    for n in (1, 2, 3, 5):
        for q in (1, 2, 3, 4, 5, 6):
            for parity in ('free', 'odd', 'even'):
                check(random_cells(rng, n, q, parity), parity)
                count += 1
    print(f'Passed {count} seeded refinements and four explicit rational examples at all signed lags.')


if __name__ == '__main__':
    main()
