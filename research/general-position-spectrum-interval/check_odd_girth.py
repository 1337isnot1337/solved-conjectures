"""Finite regression for the proof excluding triangles and five-cycles."""

from collections import Counter
from itertools import combinations

counts = Counter()


def vertices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def neighbours(graph, mask):
    result = 0
    for i in vertices(mask):
        result |= graph[i]
    return result


def path_graphs(n):
    """All supergraphs of the labelled path with no triangle or five-cycle."""
    graph = [0] * n
    for i in range(n - 1):
        graph[i] |= 1 << (i + 1)
        graph[i + 1] |= 1 << i
    chords = [(i, j) for i, j in combinations(range(n), 2) if j > i + 1]

    def extend(start):
        yield graph
        for k in range(start, len(chords)):
            i, j = chords[k]
            # An existing four-step walk, including a padded two-step walk,
            # would close to an odd walk of length five.
            walk = graph[i]
            for _ in range(3):
                walk = neighbours(graph, walk)
            if walk & (1 << j):
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from extend(k + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from extend(0)


def bipartite(graph, mask):
    while mask:
        frontier = mask & -mask
        while frontier:
            reached = neighbours(graph, frontier)
            if reached & frontier:
                return False
            mask ^= frontier
            frontier = reached & mask
    return True


def forward(graph, order):
    """Return selected-neighbour tests for edges directed forward."""
    before = 0
    tests = []
    for v in order:
        tests.append((1 << v, graph[v] & before, graph[v] & ~before))
        before |= 1 << v
    return tests


def transitive(tests, selected):
    for vertex, incoming, outgoing in tests:
        if selected & vertex and selected & incoming and selected & outgoing:
            return False
    return True


def check_double_star(graph, a, b):
    x, y = graph[b], graph[a]
    a1, a2 = list(vertices(y ^ (1 << b)))[:2]
    b1, b2 = list(vertices(x ^ (1 << a)))[:2]
    f = x | y
    assert not x & y
    u, w = neighbours(graph, x) & ~f, neighbours(graph, y) & ~f
    assert not u & w
    for part in (u | y, w | x):
        assert not neighbours(graph, part) & part

    size = 1 << len(graph)
    six = [a1, a, a2, b1, b, b2]
    rest = (size - 1) & ~(sum(1 << i for i in six) | u | w)
    left, right = list(vertices(u)), list(vertices(rest)) + list(vertices(w))
    tests = forward(graph, left + six + right)
    # All of Y first and X last implements the claimed reorientation.
    outside = [v for v in left + right if not f & (1 << v)]
    restored = forward(graph, list(vertices(y)) + outside + list(vertices(x)))
    counts['double stars'] += 1
    for s in range(size):
        if transitive(tests, s):
            assert (f & ~s).bit_count() >= 2
            assert transitive(restored, s | f)
            counts['extensions'] += 1


def check(graph):
    counts['graphs'] += 1
    n = len(graph)
    all_vertices = (1 << n) - 1
    high = [v for v in range(n) if graph[v].bit_count() >= 3]
    for a, b in combinations(high, 2):
        if graph[a] & (1 << b):
            check_double_star(graph, a, b)
            return
    if bipartite(graph, all_vertices ^ 1):
        return
    assert bipartite(graph, all_vertices ^ 1 ^ (1 << (n - 1)))
    assert n >= 9 or (n == 8 and graph[1] & (1 << 7))
    tests = forward(graph, range(n))
    assert all(s.bit_count() <= n - 3 or not transitive(tests, s)
               for s in range(1 << n))
    counts['eight vertices' if n == 8 else 'nine vertices'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    for n in range(2, 10):
        for graph in path_graphs(n):
            check(graph)
    print(dict(counts))
