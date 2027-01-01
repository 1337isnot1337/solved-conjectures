"""Joint binary profiles of passing frames split into four or five triples."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from frame import B, variable, win


def profile(f, bits):
    # The bad triples are 0,...,f-1. Each six-pairing is indexed by XOR of its two labels.
    g = sum(bits)
    cols = [1, f, g, f * (f - 1), g * (g - 1), f * g, 0, 0, 0]
    pairs = [(i, j) for i in range(3) for j in range(i, 3)]
    sums = [0] * len(pairs)
    for a in range(f, 4):
        rows = []
        for b in range(4):
            if a != b:
                x, y = int(b < f), bits[(b ^ a) - 1]
                rows.append((x, y, x | y))
                cols[6] += x * y
        hits = sum(r[2] for r in rows)
        cols[7] += int(hits == 0)
        cols[8] += int(hits == 2)
        for k, (i, j) in enumerate(pairs):
            sums[k] += sum(u[i] * v[j] for p, u in enumerate(rows) for q, v in enumerate(rows) if p != q)
    return tuple(cols + sums)


def four_masks(parent, child, arm, X, Y):
    assert (parent.h, child.h) == (12, 9)
    m = parent.moment
    forms = [
        parent.p,
        4 * parent.avg(B),
        3 * parent.avg(G),
        12 * m(B, B, 0),
        6 * m(G, G, 3),
        12 * m(B, G, 3),
        12 * arm(X, Y, 3),
        4 * win,
        12 * (3 * child.avg(B) - child.p - 2 * child.moment(B, B, 0) + win),
    ]
    fields = (X, Y, B)
    forms += [24 * arm(i, j, 0) for k, i in enumerate(fields) for j in fields[k:]]
    columns = four
    weights = [variable("four_mask", i) for i in range(len(columns))]
    parent.model.ge(*weights)
    for i, value in enumerate(forms):
        parent.model.eq(value - sum(c[i] * w for c, w in zip(columns, weights)))


G = (6, "B")
four = sorted({profile(f, bits) for f in range(5) for bits in product(range(2), repeat=3)})
assert len(four) == 22
where = {p: i for i, p in enumerate(four)}


@cache
def index(xs, gs):
    order = sorted(range(4), key=lambda i: -xs[i])
    f = sum(xs)
    # Complementary pairs have equal bits, so first row suffices.
    g = tuple(gs[(order[0] ^ order[j]) - 1] for j in (1, 2, 3))
    return where[profile(f, g)]


def sample(f, bits):
    edges = list(combinations(range(5), 2))
    g = sum(bits)
    y = [[0] * 5 for _ in range(5)]
    for (i, j), v in zip(edges, bits, strict=True):
        y[i][j] = y[j][i] = v
    d = [sum(row) for row in y]
    g1 = sum(m * (m - 1) for m in d)
    fg = sum(d[:f])
    out = [1, f, g, f * (f - 1), fg, f * g - fg, g1, g * (g - 1) - g1]
    # for each allowed split a, sample the two inherited triple fields and B.
    c = Counter()
    xy = 0
    joint = [0] * 6
    mixed = [0] * 2
    for a in range(f, 5):
        r = [i for i in range(5) if i != a]
        x = [int(i < f) for i in r]
        v = [y[a][i] for i in r]
        z = [i | j for i, j in zip(x, v)]
        # Both complementary pairs in the child are possible
        # representatives of the same parent cut with a on one side.
        w = [y[r[0]][r[j]] | y[r[k]][r[l]] for j, k, l in [(1, 2, 3), (2, 1, 3), (3, 1, 2)]]
        c[index(tuple(z), tuple(w))] += 1
        xy += sum(i * j for i, j in zip(x, v))
        for j, (s, t) in enumerate(combinations_fields(x, v, z)):
            joint[j] += sum(s) * sum(t) - sum(i * k for i, k in zip(s, t))
        mixed[0] += sum(x) * sum(w)
        mixed[1] += sum(v) * sum(w)
    return tuple(out + [xy] + joint + mixed + [c[j] for j in range(len(four))])


def combinations_fields(x, y, z):
    return ((x, x), (x, y), (x, z), (y, y), (y, z), (z, z))


def five_masks(parent, child, arm, X, Y):
    assert (parent.h, child.h) == (15, 12)
    m = parent.moment
    forms = [
        parent.p,
        5 * parent.avg(B),
        10 * parent.avg(G),
        20 * m(B, B, 0),
        20 * m(B, G, 3),
        30 * m(B, G, 0),
        60 * m(G, G, 3),
        30 * m(G, G, 0),
        20 * arm(X, Y, 3),
    ]
    forms += [60 * arm(i, j, 0) for i, j in combinations_fields(X, Y, B)]
    forms += [60 * arm(i, G, 3) for i in (X, Y)]
    forms += [5 * variable("four_mask", i) for i in range(len(four))]
    cols = sorted({sample(f, bits) for f in range(6) for bits in product((0, 1), repeat=10)})
    assert len(cols) == 527
    weights = [variable("five_mask", j) for j in range(len(cols))]
    parent.model.ge(*weights)
    for i, v in enumerate(forms):
        parent.model.eq(v - sum(c[i] * w for c, w in zip(cols, weights) if c[i]))
