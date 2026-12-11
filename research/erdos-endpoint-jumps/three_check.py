"""Finite link check and rational tests for the three-uniform boundary family."""

from fractions import Fraction as Q
from itertools import combinations, product


def triples(n):
    """Vertices 3*i+t have row i and color t modulo three."""
    edges = set()
    for u, v, w in combinations(range(3 * n), 3):
        if len({u // 3, v // 3, w // 3}) != 2 and len({u % 3, v % 3, w % 3}) == 3:
            edges.add((u, v, w))
    for i, j, t in product(range(n), range(n), range(3)):
        if i != j:
            edges.add(tuple(sorted((3*i + t, 3*i + (t+1) % 3, 3*j + (t+1) % 3))))
    return edges


def pair(u, v):
    return 1 << (9 * min(u, v) + max(u, v))


def forbidden(n):
    """Sufficient sets of link pairs for a small witness using the new vertex."""
    edges = triples(n)
    vertices = range(3*n)
    clauses = set()
    for edge in edges:
        # Any two link edges in a base triple give three edges on four vertices.
        for r, s in combinations([pair(*p) for p in combinations(edge, 2)], 2):
            clauses.add(r | s)
        # Book with the new vertex in the central pair.
        for u in set(vertices).difference(edge):
            clauses.add(sum(pair(u, x) for x in edge))
    for u, v in combinations(vertices, 2):
        neighbors = [x for x in vertices if tuple(sorted((u, v, x))) in edges]
        # Book with the new vertex on a page.
        for x, y in combinations(neighbors, 2):
            clauses.add(pair(u, v) | pair(x, y))
    for subset in combinations(vertices, 4):
        count = sum(t in edges for t in combinations(subset, 3))
        # Five edges on five vertices, including the new vertex.
        for extra in combinations(combinations(subset, 2), 5 - count):
            clauses.add(sum(pair(*edge) for edge in extra))
    return clauses


def options(i, j, k):
    return [sum(mask) for mask in combinations(
        [pair(3*i + s, 3*j + t) for s in range(3) for t in range(3)], k)]


def extend(choices, banned):
    """Backtrack only through link masks avoiding every whole forbidden clause."""
    if not choices:
        yield ()
        return
    possible = 0
    for group in choices[1:]:
        for mask in group:
            possible |= mask
    for mask in choices[0]:
        if any(b & mask == b for b in banned):
            continue
        rest = {b & ~mask for b in banned if b & ~(mask | possible) == 0}
        for tail in extend(choices[1:], rest):
            yield (mask,) + tail


def local_checks():
    # Only minimal edge counts matter. Deleting link edges cannot create a witness.
    two = forbidden(2)
    assert not list(extend([[pair(0, 1)], options(0, 1, 3)], two))
    three = forbidden(3)
    for sizes in [(4, 4, 1), (4, 3, 2), (3, 3, 3), (3, 3, 2)]:
        choices = [options(i, j, k) for (i, j), k in zip(combinations(range(3), 2), sizes)]
        found = set(extend(choices, three))
        expected = set()
        if sizes == (3, 3, 2):
            for t in range(3):
                u, v = (t + 1) % 3, (t + 2) % 3

                def swap(i, j):
                    return pair(3*i + u, 3*j + v) | pair(3*i + v, 3*j + u)

                expected.add((swap(0, 1) | pair(t, 3+t), swap(0, 2) | pair(t, 6+t),
                              swap(1, 2)))
        assert found == expected, (sizes, len(found), found ^ expected)
        print(sizes, len(found), "surviving link masks")


def check_family(n):
    edges = triples(n)
    assert len(edges) == n**3
    assert {p for edge in edges for p in combinations(edge, 2)} == set(combinations(range(3*n), 2))
    for u, v in combinations(range(3*n), 2):
        for i in range(n):
            count = sum(tuple(sorted((u, v, 3*i + t))) in edges for t in range(3))
            assert count == ((u + (u//3 != i)) % 3 != (v + (v//3 != i)) % 3)
    w = [Q((i*i + 7*i + 11) % 23, 29) for i in range(3*n)]
    A, B, C = [sum(w[t::3]) for t in range(3)]
    expanded = sum(w[x] * w[y] * w[z] for x, y, z in edges)
    short = A * B * C
    for i in range(n):
        a, b, c = w[3*i:3*i+3]
        short += a*b*(B-C-b+c) + b*c*(C-A-c+a) + c*a*(A-B-a+b)
    assert short == expanded


if __name__ == "__main__":
    for n in range(1, 9):
        check_family(n)
    print("Row counts, pair coverage, completion counts and polynomial checks passed.")
    local_checks()
