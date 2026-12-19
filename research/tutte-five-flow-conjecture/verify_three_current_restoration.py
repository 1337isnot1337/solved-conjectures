"""Exact six-port span, mixed-moment bounds and a twenty-site physical graph."""

from collections import Counter
from fractions import Fraction
from itertools import product

from verify_two_site_dipole_correlations import UNITS, flows, partitions


PHASE = {1: 1, 2: 1j, 3: -1j, 4: -1}
OLD = [(1, 4, b, 5 - b, c, 5 - c) for b, c in product(UNITS, repeat=2)]
NEW = [(1, x, b, (-1 - x - b) % 5, c, 5 - c)
       for x, b, c in product((1, 2, 3), UNITS, UNITS) if (1 + x + b) % 5]
PARTS = [blocks for blocks in partitions(6) if min(map(len, blocks)) >= 2]

# Twice the coefficients, grouped by (x,b), c=1,2,3,4 left to right.
REAL = [
    (-2, 2, -2, 2), (2, -2, 2, -2), (0, 0, 0, 0),
    (0, 0, 0, 0), (1, -1, 1, -1), (-1, 1, -1, 1),
    (1, 1, -1, -1), (0, 0, 0, 0), (-1, -1, 1, 1),
]
IMAG = [
    (2, 2, -2, -2), (-2, -2, 2, 2), (0, 0, 0, 0),
    *((0, 0, 0, 0),) * 6,
]


def indicator(word, blocks):
    return int(all(sum(word[i] for i in block) % 5 == 0 for block in blocks))


def nullspace(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    n = len(rows[0])
    pivots = []
    for j in range(n):
        p = len(pivots)
        i = next((i for i in range(p, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[p], rows[i] = rows[i], rows[p]
        divisor = rows[p][j]
        rows[p] = [x / divisor for x in rows[p]]
        for k, row in enumerate(rows):
            if k != p and row[j]:
                rows[k] = [x - row[j] * y for x, y in zip(row, rows[p])]
        pivots.append(j)
    kernel = []
    for j in sorted(set(range(n)) - set(pivots)):
        v = [Fraction(0)] * n
        v[j] = 1
        for i, k in enumerate(pivots):
            v[k] = -rows[i][j]
        kernel.append(v)
    return kernel


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_space():
    ordinary = [[indicator(w, blocks) for blocks in PARTS] for w in OLD]
    restored = [[indicator(w, blocks) for blocks in PARTS] for w in NEW]
    assert (len(PARTS), len(ordinary), len(restored)) == (41, 16, 36)
    kernel = nullspace(restored)
    assert len(kernel) == 41 - 23
    restricted = [[dot(v, r) for r in ordinary] for v in kernel]
    assert len(nullspace(restricted)) == 16 - 6
    assert len(nullspace(zip(*ordinary))) == 16 - 13

    predicted = [[1] * 16]
    for i in (0, 2):
        for sign in (1, -1):
            predicted.append([int((w[4] - sign * w[i]) % 5 == 0) for w in OLD])
    predicted.append([int(PHASE[w[2]].real * (PHASE[w[4]] ** 2).real) for w in OLD])
    assert len(nullspace(predicted)) == len(nullspace(predicted + restricted)) == 10

    weights = [complex(r, i) for re, im in zip(REAL, IMAG) for r, i in zip(re, im)]
    assert len(weights) == len(restored) and max(max(abs(z.real), abs(z.imag)) for z in weights) == 2
    for blocks in PARTS:
        moment = sum(PHASE[w[2]] * PHASE[w[4]] * indicator(w, blocks) for w in OLD)
        assert 2 * moment == sum(z * indicator(w, blocks) for z, w in zip(weights, NEW))
    print("41 partition indicators; ranks 23, 29, 13; all 41 complex count identities passed")


K4 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
PRISM = [(0, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (1, 5), (2, 5), (3, 5)]


def ordinary_cell(edges, output):
    n = 1 + max(map(max, edges))
    entries = {x: [] for x in UNITS}
    for values, stars in flows(n, edges, [0] * n):
        entries[values[0]].append((values[output], tuple(tuple(stars[u]) for u in edges[output])))
    return entries


def cell_table(edges, output):
    """Cut edge 0 and edge output, retaining the outward signs at both ends."""
    n = 1 + max(map(max, edges))
    inside = [e for i, e in enumerate(edges) if i not in (0, output)]
    owners = edges[0] + edges[output]
    table = Counter()
    for w in product(UNITS, repeat=4):
        if sum(w) % 5:
            continue
        demand = [0] * n
        for u, x in zip(owners, w):
            demand[u] -= x
        table[w] = sum(1 for _ in flows(n, inside, demand))
    return table


def join(left, right):
    result = Counter()
    for (i, j, a, b), count in left.items():
        for f, ff in product(UNITS, repeat=2):
            result[i, j, f, ff] += count * right[5 - b, 5 - a, f, ff]
    return result


def check_graph():
    # Central triple of parallel wires. Replace each of the first two by its filter,
    # then replace the filter's output wire by a buffer containing the final mark.
    even = ordinary_cell(K4, 5)
    odd = ordinary_cell(PRISM, 2)
    buff = ordinary_cell(K4, 1)
    assert Counter(a for a, _ in even[1]) == {1: 2, 2: 1, 3: 1, 4: 2}
    assert Counter(a for a, _ in odd[1]) == {1: 4, 2: 3, 3: 3, 4: 2}

    star_counts = [Counter() for _ in range(4)]
    joint = Counter()
    for a, b in product(UNITS, repeat=2):
        c = (-a - b) % 5
        if not c:
            continue
        for (u, _), (v, _) in product(even[a], odd[b]):
            for (f, fs), (g, gs) in product(buff[u], buff[v]):
                joint[f, g, c] += 1
                for counts, star, mark in zip(star_counts, fs + gs, (g, g, f, f)):
                    counts[star, mark] += 1
    assert all(len(counts) == 48 and set(counts.values()) == {648} for counts in star_counts)
    m = sum(n * PHASE[f] ** 2 * PHASE[g] * PHASE[h] for (f, g, h), n in joint.items())
    assert sum(joint.values()) == 31104 and m == 64 + 128j

    # Independent full six-port tensor, without assuming any of the six-port identities.
    buffer = cell_table(K4, 1)
    arm_a = join(cell_table(K4, 5), buffer)
    arm_b = join(cell_table(PRISM, 2), buffer)
    def six(w):
        f, ff, g, gg, c, cc = w
        total = 0
        for i, j in product(UNITS, repeat=2):
            k, ell = (-i - c) % 5, (-j - cc) % 5
            total += arm_a[5 - j, 5 - i, f, ff] * arm_b[(-ell) % 5, (-k) % 5, g, gg]
        return total
    assert all(six(w) == joint[w[0], w[2], w[4]] for w in OLD)
    count = 4 * sum(six(w) for w in NEW)
    assert count == 23040 and max(abs(m.real), abs(m.imag)) <= count
    print(f"native count 31104; all four independent stars; moment {m}; restored count {count}")


if __name__ == "__main__":
    check_space()
    check_graph()
