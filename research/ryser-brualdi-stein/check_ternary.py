"""Finite checks for the lifting results in TERNARY.md. No external packages."""

from collections import Counter
from itertools import combinations, product


def lines(cells, order, multiplicity):
    """Check a set of cells via the three projections."""
    assert len(set(cells)) == len(cells)
    for i in range(3):
        counts = Counter(cell[i] for cell in cells)
        assert all(0 <= x < order for x in counts)
        if multiplicity == 1:
            assert len(counts) == len(cells) == order - 1
        else:
            assert counts == {x: multiplicity for x in range(order)}


def cyclic_pair(n):
    return [(i, (i + j) % n, (2 * i + j) % n)
            for i in range(n) for j in range(2)]


def block(v, q, a, b, t):
    i, j, k = v
    return [(q*i+x, q*j+y, q*k+(a*x+b*y+t) % q)
            for x, y in product(range(q), repeat=2)]


def compatible(cells):
    return all(len({cell[i] for cell in cells}) == len(cells) for i in range(3))


def mask(cells, order):
    return sum(1 << (order*i + x)
               for cell in cells for i, x in enumerate(cell))


def ternary():
    # The four base cells are (0,0), (0,1), (1,1), (1,0), in this order.
    # Fix the first as red. The other three give all possible blue pairs.
    vertices = cyclic_pair(2)
    labels = list(product((1, 2), (1, 2), range(3)))
    options = {}
    for v in vertices:
        for tag in labels:
            cells = block(v, 3, *tag)
            triples = [set(t) for t in combinations(cells, 3) if compatible(t)]
            assert len(triples) == 3
            size = 2 if v == vertices[0] else 1
            choices = []
            for selected in combinations(cells, size):
                if not compatible(selected):
                    continue
                extending = [t for t in triples if set(selected) <= t]
                assert len(extending) == 1
                choices.append(mask(selected, 6))
            assert len(choices) == len(set(choices)) == 9
            options[v, tag] = choices

    # Count by disjointness of selected cells, without solving the vertex equations.
    counts = Counter()
    for tags in product(labels, repeat=4):
        red, blue1, blue2, blue3 = (options[v, t] for v, t in zip(vertices, tags))
        actual = 0
        for x in red:
            for y in blue1:
                if x & y:
                    continue
                for z in blue2:
                    if (x | y) & z:
                        continue
                    actual += sum(((x | y | z) & u) == 0 for u in blue3)

        # A left relation, if it exists, has a unique normalization.
        relations = []
        for rest in product((1, 2), repeat=3):
            lam = (1,) + rest
            weights = Counter()
            for v, (a, b, _), w in zip(vertices, tags, lam):
                for i, coeff in enumerate((a, b, -1)):
                    weights[i, v[i]] += coeff * w
            if all(x % 3 == 0 for x in weights.values()):
                relations.append(lam)
        assert len(relations) <= 1
        expected = 72
        if relations:
            rhs = sum(w*t for w, (_, _, t) in zip(relations[0], tags))
            expected = 81 if rhs % 3 else 54
        assert actual == expected, (tags, actual, expected)
        counts[actual] += 1
    assert counts == {54: 864, 72: 18144, 81: 1728}
    print("Ternary blocks over order two:", dict(sorted(counts.items())))


def binary():
    # Enumerate one point from each surviving block. Complete by symbol pairs.
    checked = 0
    for n in (2, 3):
        vertices = cyclic_pair(n)
        lines(vertices, n, 2)
        for twists in product(range(2), repeat=2*n):
            cells = [block(v, 2, 1, 1, t) for v, t in zip(vertices, twists)]
            for omit, v in enumerate(vertices):
                others = [i for i in range(2*n) if i != omit]
                count = 0
                for points in product(*(cells[i] for i in others)):
                    if not compatible(points):
                        continue
                    lines(points, 2*n, 1)
                    pairs = [e for i, p in zip(others, points)
                             for e in cells[i] if e[2] == p[2]]
                    missing, = set(range(2*n)) - {p[2] for p in points}
                    assert missing // 2 == v[2]
                    pairs.extend(e for e in cells[omit] if e[2] == missing)
                    lines(pairs, 2*n, 2)
                    assert set(points) <= set(pairs)
                    count += 1
                assert count == 2**(n+1)
                checked += 1
    assert checked == 448
    print("Binary twist and deletion cases:", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    ternary()
    binary()
