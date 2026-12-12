"""Exact local checks for the K15 conditional overlap inequalities."""

from itertools import combinations
from math import comb


def partial(points):
    if not points:
        yield ()
        return
    x, rest = points[0], points[1:]
    yield from partial(rest)
    for j, y in enumerate(rest):
        for matching in partial(rest[:j] + rest[j + 1:]):
            yield ((1 << x) | (1 << y),) + matching


def complete(n, inside):
    old = (1 << n) - 1
    leaves = old ^ sum(inside)
    k = leaves.bit_count()
    assert k <= 16 - n
    links = tuple((1 << i) | (1 << (n + j)) for j, i in enumerate(
        i for i in range(n) if leaves >> i & 1))
    tail = tuple(3 << i for i in range(n + k, 16, 2))
    return inside + links + tail


def closed(matching, block):
    return int(all((edge & block) in (0, edge) for edge in matching))


def local_types():
    A, B = 14, 112
    outside = ((1 << 9) - 1) << 7
    triples = [sum(1 << i for i in t) for t in combinations(range(7, 16), 3)]
    count, rows = 0, set()
    for inside in partial(tuple(range(7))):
        count += 1
        f = complete(7, inside)
        r, s = (sum(bool(e & 1) and bool(e & u) for e in inside) for u in (A, B))
        i, j = (sum(e & u == e for e in inside) for u in (A, B))
        k = len(inside) - r - s - i - j
        rows.add((r, s, i, j, k))
        a, b, e = (closed(f, u) for u in (1 | A, 1 | B, A | B))
        t = 1 + len(inside)

        def attachments(u, v):
            if any(edge & u and edge & u != edge for edge in inside):
                return 0
            return comb(t, v)

        score = (1 - r - s) * t + attachments(A, i) + attachments(B, j) + comb(t, 3)
        direct = sum(closed(f, u) for c in triples
                     for u in (1 | c, A | c, B | c, outside ^ c))
        assert direct == score
        assert score >= 2 - r - s + 2 * (i + j) - a - b + 2 * e
        assert 2 * score <= 6 - 4 * (r + s) + 7 * (i + j) + 3 * k + e
    assert (count, len(rows)) == (232, 24)
    print("Verified 232 partial matchings, 24 types and both affine bounds.")


def spectrum():
    # The disjointness matrix sends the indicator of containing J
    # to the indicated multiple of the indicator of avoiding J.
    triples = [sum(1 << i for i in t) for t in combinations(range(9), 3)]
    disjoint = [[u for u in triples if not u & v] for v in triples]
    assert all(len(row) == 20 for row in disjoint)
    values = []
    for j in range(4):
        factor = comb(6 - j, 3 - j)
        values.append((-1) ** j * factor)
        for subset in combinations(range(9), j):
            mask = sum(1 << i for i in subset)
            for t, row in zip(triples, disjoint, strict=True):
                assert sum(u & mask == mask for u in row) == factor * int(not t & mask)
    assert values == [20, -10, 4, -1]
    print("Verified the four disjointness multipliers", values)


if __name__ == "__main__":
    local_types()
    spectrum()

