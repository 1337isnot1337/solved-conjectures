"""Finite checks for the counting steps in THRESHOLD.md."""

from itertools import combinations, product


def check_extremal():
    # Enumerate every graph on two triples. Triangles contained in the
    # second triple are allowed.
    vertices = range(6)
    edges = list(combinations(vertices, 2))
    forbidden = [sum(1 << edges.index(e) for e in combinations(triple, 2))
                 for triple in combinations(vertices, 3) if min(triple) < 3]
    maximum = max(mask.bit_count() for mask in range(1 << len(edges))
                  if not any(mask & f == f for f in forbidden))
    assert maximum == 9
    print('32768 graphs on two triples, maximum', maximum)


def check_triangles():
    # All pairs of four-by-three incidence matrices (rows for P, columns
    # for S) and internal graphs on S. Count with a direct triangle loop.
    pairs = list(combinations(range(3), 2))
    trials = 0
    for rows in product(range(8), repeat=4):
        for mask in range(8):
            edges = [(i, j) for k, (i, j) in enumerate(pairs) if mask >> k & 1]
            total = 0
            for selected in rows:
                for i, j in edges:
                    bits = (1 << i) | (1 << j)
                    if selected & bits == bits:
                        total += sum(r & bits == bits for r in rows)
            counts = [sum((r >> i) & (r >> j) & 1 for r in rows)
                      for i, j in edges]
            assert total == sum(x*x for x in counts)
            assert sum(counts)**2 <= len(edges)*total
            trials += 1
    print(trials, 'incidence and edge patterns checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_extremal()
    check_triangles()
