"""Direct finite checks of the two interlacement parities, using Python 3.10+.

Letters 2i and 2i+1 form a matching pair. Parallel edges are distinct.
"""
from collections import Counter
from itertools import combinations


def positions(word):
    n = len(word) // 2
    assert n > 0 and n % 2 == 0
    visits = [[] for _ in range(n)]
    for i, v in enumerate(word):
        assert 0 <= v < n
        visits[v].append(i)
    assert all(len(p) == 2 for p in visits)
    return visits


def interlacement(visits):
    return [
        {j for j, (c, d) in enumerate(visits) if a < c < b < d or c < a < d < b}
        for a, b in visits
    ]


def alternating_paths(visits):
    """Count paths from a to b by traversing a matching edge first."""
    n = len(visits)
    adj = interlacement(visits)
    paths = Counter()

    def visit(first, last, used):
        if len(used) == n:
            if first < last:
                paths[first, last] += 1
            return
        for j in adj[last] - used:
            visit(first, j ^ 1, used | {j, j ^ 1})

    for i in range(n):
        visit(i, i ^ 1, {i, i ^ 1})
    # Removing the unique interlacing edge at vertex 0 breaks a cycle
    # into one of the paths just counted.
    cycles = sum(paths[0, j] for j in adj[0])
    return paths, cycles


def check(word):
    """Compare both predictions with a direct enumeration of marked visits."""
    visits = positions(word)
    n = len(visits)
    paths, cycles = alternating_paths(visits)
    endpoints = list(combinations(range(n), 2))
    marks = Counter()
    roots = Counter()
    total = 0
    for x in range(1 << n):
        chosen = {p[(x >> v) & 1] for v, p in enumerate(visits)}
        order = [word[i] for i in sorted(chosen)]
        if len({v // 2 for v in order[1::2]}) != n // 2:
            continue
        total += 1
        for a, b in endpoints:
            marks[a, b, (x >> a) & 1, (x >> b) & 1] += 1
        # Directly orient each circuit edge. Reversal swaps the two choices
        # of the majority direction at the root.
        direction = 1
        edges = []
        for i in range(2 * n):
            if i in chosen:
                direction = -direction
            edges.append(direction)
        bias = []
        for v, (a, b) in enumerate(visits):
            local = [-edges[a - 1], edges[a], -edges[b - 1], edges[b]]
            s = sum(local)
            assert abs(s) == 2
            bias.append(s)
            roots[v, local.index(-s // 2)] += 1
        assert all(bias[i] == -bias[i + 1] for i in range(0, n, 2))

    for a, b in endpoints:
        for i in range(2):
            for j in range(2):
                assert (marks[a, b, i, j] - paths[a, b]) % 2 == 0
    for v in range(n):
        for h in range(4):
            assert (roots[v, h] - cycles) % 2 == 0
    return total, sum(p % 2 for p in paths.values()), cycles


def words(n):
    """Each new letter gets the next label. The pairing is fixed by labels."""
    def extend(prefix, introduced, open_letters):
        if len(prefix) == 2 * n:
            yield prefix
            return
        for v in open_letters:
            yield from extend(prefix + [v], introduced, open_letters - {v})
        if introduced < n:
            yield from extend(prefix + [introduced], introduced + 1,
                              open_letters | {introduced})

    yield from extend([], 0, set())


def edge_connectivity(word):
    """Also check that this example is a simple graph."""
    n = len(word) // 2
    edges = list(zip(word, word[1:] + word[:1]))
    edges.extend((i, i + 1) for i in range(0, n, 2))
    assert all(i != j for i, j in edges)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    return min(sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
               for s in range(1, 1 << (n - 1)))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def check_cut_rank(word):
    """Check all bisections and all nonempty proper cuts in each example."""
    visits = positions(word)
    n = len(visits)
    k = n // 2
    rows = [sum(1 << j for j in row) for row in interlacement(visits)]
    full = (1 << n) - 1
    edges = list(zip(word, word[1:] + word[:1]))
    neighbors = [set() for _ in range(n)]
    for v, w in edges:
        neighbors[v].add(w)
        neighbors[w].add(v)
    cuts = []
    for x in range(1, full):
        remaining = {i for i in range(n) if x >> i & 1}
        size = len(remaining)
        boundary = sum((v in remaining) != (w in remaining) for v, w in edges)
        components = 0
        while remaining:
            components += 1
            queue = [remaining.pop()]
            while queue:
                reachable = neighbors[queue.pop()] & remaining
                queue.extend(reachable)
                remaining -= reachable
        cuts.append((x, size, boundary // 2, components))

    paths, _ = alternating_paths(visits)
    minors = Counter()
    best = 0
    for first in combinations(range(n), k):
        s = sum(1 << v for v in first)
        t = full ^ s
        r = rank(rows[v] & t for v in first)
        for x, size, half_boundary, components in cuts:
            imbalance = abs(2 * (s & x).bit_count() - size)
            assert k - r >= imbalance - half_boundary + components
        if len({v // 2 for v in first}) != k:
            continue
        best = max(best, r)
        for a in first:
            for b in range(a + 1, n):
                if t >> b & 1:
                    cols = t ^ (1 << b)
                    minors[a, b] += rank(rows[v] & cols for v in first if v != a) == k - 1
    for ab in combinations(range(n), 2):
        assert (minors[ab] - paths[ab]) % 2 == 0
    return best


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n, expected in [(2, 3), (4, 105), (6, 10395)]:
        count = 0
        for w in words(n):
            check(w)
            count += 1
        assert count == expected
        print(n, "letters,", count, "words", flush=True)
    k6 = [0, 2, 1, 3, 0, 4, 1, 5, 2, 4, 3, 5]
    bipartite = [0, 3, 4, 1, 6, 3, 8, 1, 2, 5, 0, 7, 2, 9, 4, 7, 8, 5, 6, 9]
    assert all(u % 2 == j % 2 for j, u in enumerate(bipartite))
    seed = [0, 2, 4, 1, 3, 0, 5, 1, 7, 2, 6, 3, 5, 7, 4, 6]
    for w in (k6, bipartite, seed):
        assert edge_connectivity(w) == 5
        result = check(w)
        best = check_cut_rank(w)
        if w == k6:
            assert result[:2] == (16, 7)
        elif w == bipartite:
            assert result[:2] == (104, 0)
            assert best == 5
        else:
            assert result[0] == 38 and result[2] % 2 == 1
        print(len(w) // 2, "vertices (choices, odd endpoint pairs, cycles)", result,
              "maximum transversal rank", best)


if __name__ == "__main__":
    main()
