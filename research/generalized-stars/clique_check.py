"""Independent small checks of the clique bounds, equality and stability. Python 3.10+."""

from collections import Counter
from itertools import combinations
from math import comb


def shadow(blocks, j):
    return frozenset(x for b in blocks for x in combinations(b, j))


def hosts(n, i, t):
    """Generate every labelled (i+1)-graph with i-degrees at most t once."""
    edges = list(combinations(range(n), i+1))
    faces = [list(combinations(e, i)) for e in edges]
    degrees = dict.fromkeys(combinations(range(n), i), 0)
    chosen = []

    def visit(start):
        yield frozenset(chosen)
        for j in range(start, len(edges)):
            if any(degrees[p] == t for p in faces[j]):
                continue
            chosen.append(edges[j])
            for p in faces[j]:
                degrees[p] += 1
            yield from visit(j+1)
            for p in faces[j]:
                degrees[p] -= 1
            chosen.pop()

    yield from visit(0)


def packing_shadows(n, i, k):
    """Enumerate block families separately, rejecting repeated i-sets."""
    blocks = list(combinations(range(n), k))
    packings, designs = set(), set()
    for b in range(comb(n, i)//comb(k, i) + 1):
        for family in combinations(blocks, b):
            covered = len(shadow(family, i))
            if covered == b*comb(k, i):
                h = shadow(family, i+1)
                packings.add(h)
                if covered == comb(n, i):
                    designs.add(h)
    return packings, designs


def check(n, i, t, r, graphs):
    k = i+t
    assert i+2 <= r <= k <= n
    tests = [(x, shadow([x], i+1)) for x in combinations(range(n), r)]
    blocks = [(x, shadow([x], i+1)) for x in combinations(range(n), k)]
    edge_eq, order_eq = set(), set()
    total = 0
    for h in graphs:
        total += 1
        # Check the inputs independently of the incremental degree counts.
        degrees = Counter(p for x in h for p in combinations(x, i))
        assert max(degrees.values(), default=0) <= t
        e = {x for x, need in tests if need <= h}
        d = comb(n, i)*comb(t, r-i) - len(e)*comb(r, i)
        gap = len(h)*comb(k, r) - len(e)*comb(k, i+1)
        assert d >= 0 and gap >= 0
        if not d:
            order_eq.add(h)
        if not gap:
            edge_eq.add(h)
        # Take all complete k-sets directly, without reconstructing link blocks.
        b = [x for x, need in blocks if need <= h]
        covered, kept, retained = (shadow(b, j) for j in (i, r, i+1))
        assert len(covered) == len(b)*comb(k, i)
        assert kept <= e and retained <= h
        missing = comb(n, i) - len(covered)
        assert missing <= comb(k, i)*d
        assert len(e-kept) <= (comb(k, r)-1)*d
        assert len(h-retained) <= comb(k, i+1)*d
        assert len(h-retained)*(i+1) <= missing*t
        m, lost = len(h-retained), len(e-kept)
        assert m*comb(k, r) == gap + lost*comb(k, i+1)
        assert lost*comb(k, i+1) <= (comb(k, r)-1)*comb(r, i)*gap
        assert m <= comb(r, i)*gap
    return total, edge_eq, order_eq


def cycle():
    h = frozenset([(0, 1), (1, 2), (2, 3), (0, 3)])
    assert all(sum(x in edge for edge in h) == 2 for x in range(4))
    e = [x for x in combinations(range(4), 2) if shadow([x], 2) <= h]
    assert len(e)*comb(2, 1) == comb(4, 1)*comb(2, 1)
    assert len(e)*comb(3, 2) == len(h)*comb(3, 2)
    assert not any(shadow([x], 2) <= h for x in combinations(range(4), 3))


def plane():
    # The 13 translates give a 2-(13,4,1) design. Deleting one block
    # preserves only the edge equality. Deleting one triple breaks both.
    b = [tuple(sorted((a+x) % 13 for x in (0, 1, 3, 9))) for a in range(13)]
    assert len(shadow(b, 2)) == len(b)*comb(4, 2) == comb(13, 2)
    h, less = shadow(b, 3), shadow(b[1:], 3)
    defect = h - {b[0][:3]}
    assert len(h) == 52 and len(less) == 48 and len(defect) == 51
    assert check(13, 2, 2, 4, [h, less, defect]) == (3, {h, less}, {h})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("n i t r  hosts  packing shadows  Steiner shadows")
    cases = [
        (6, 1, 2, 3, 1858, 31, 10),
        (6, 1, 3, 3, 12068, 16, 0),
        (6, 1, 3, 4, 12068, 16, 0),
        (4, 2, 2, 4, 16, 2, 1),
        (5, 2, 3, 4, 1024, 2, 1),
        (5, 2, 3, 5, 1024, 2, 1),
        (6, 2, 2, 4, 33652, 16, 0),
    ]
    for n, i, t, r, *expected in cases:
        total, edge_eq, order_eq = check(n, i, t, r, hosts(n, i, t))
        assert (edge_eq, order_eq) == packing_shadows(n, i, i+t)
        counts = [total, len(edge_eq), len(order_eq)]
        assert counts == expected
        print(n, i, t, r, *counts)
    cycle()
    plane()
    print("C4 and three examples on 13 points passed.")
