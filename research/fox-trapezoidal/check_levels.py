"""Exact checks for the arborescence volume formula and winding-level counts."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod


def arcs(word):
    """A cycle of color j visits the letters j-1 and j, alternating directions."""
    edges = []
    for j in range(max(word) + 2):
        path = [i for i, v in enumerate(word) if j in (v, v + 1)]
        if j % 2:
            path.reverse()
        edges.extend((u, v, j) for u, v in zip(path, path[1:] + path[:1]))
    return edges


def trees(n, edges, root):
    """Enumerate one incoming edge per nonroot vertex and test reachability."""
    incoming = [[e for e in edges if e[1] == v] for v in range(n) if v != root]
    table = Counter()
    colors = range(max(j for u, v, j in edges) + 1)
    for choice in product(*incoming):
        reached = {root}
        for _ in range(n - 1):
            reached.update(v for u, v, _ in choice if u in reached)
        if len(reached) == n:
            counts = Counter(j for _, _, j in choice)
            table[tuple(counts[j] for j in colors)] += 1
    return table


def check_log_concavity(row):
    for i in range(min(row), max(row) + 1):
        if not row[i] or row[i] ** 2 < row[i - 1] * row[i + 1]:
            raise AssertionError(row)


def check_levels(word):
    n = len(word)
    edges = arcs(word)
    table = trees(n, edges, 0)
    if table != trees(n, edges, n - 1):
        raise AssertionError(("root", word))
    h = max(word) + 1
    beta = [word.count(i) - 1 for i in range(h)] + [0]
    offset = [sum(c == j for _, _, c in edges) - 1 - beta[j] for j in range(h + 1)]
    box = {}
    for k in product(*(range(b + 1) for b in beta)):
        a = tuple(offset[j] + k[j] - k[j - 1] for j in range(h + 1))
        if not table[a]:
            raise AssertionError(("missing", word, k))
        box[k[:-1]] = table[a]
    if len(table) != len(box):
        raise AssertionError(("extra", word))
    # Freeze coordinates outside an interval and test all binary colorings inside.
    for lo in range(h):
        for hi in range(lo + 1, h + 1):
            for colors in product((0, 1), repeat=hi - lo):
                bits = (0,) + colors
                rows = defaultdict(Counter)
                for k, value in box.items():
                    exp = sum((bits[i] - bits[i + 1]) * k[i + lo]
                              for i in range(hi - lo))
                    weight = prod((i + 2) ** k[i] for i in range(lo, hi))
                    rows[k[:lo] + k[hi:]][exp] += value * weight
                for row in rows.values():
                    check_log_concavity(row)
    return box


def projected_unit_vectors(n, edges):
    """Kill a fixed spanning tree by potentials to coordinatize the quotient."""
    kept = {0}
    tree = []
    while len(kept) < n:
        i, u, v = next((i, u, v) for i, (u, v, _) in enumerate(edges)
                       if u in kept and v not in kept)
        kept.add(v)
        tree.append((i, u, v))
    basis = []
    for j in range(len(edges)):
        f = [0] * n
        for i, u, v in tree:
            f[v] = f[u] + (i == j)
        basis.append(tuple((i == j) + f[u] - f[v] for i, (u, v, _) in enumerate(edges)))
    return basis


def lattice_count(edges, vectors, sizes):
    """Count projected nonnegative integral representatives of given color totals."""
    pts = {(0,) * len(edges)}
    for j, count in enumerate(sizes):
        items = [x for x, (_, _, c) in zip(vectors, edges) if c == j]
        sums = {tuple(map(sum, zip(*sub))) for sub in combinations_with_replacement(items, count)}
        if count:
            pts = {tuple(a + b for a, b in zip(x, y)) for x in pts for y in sums}
    return len(pts)


def check_volume(n, edges, sizes):
    d = len(edges) - n + 1 - len(sizes)
    caps = [sum(c == j for _, _, c in edges) - 1 for j in range(len(sizes))]
    formula = 0
    for a, count in trees(n, edges, 0).items():
        b = [cap - degree for cap, degree in zip(caps, a)]
        formula += count * (factorial(d) // prod(map(factorial, b))) * prod(
            x ** exp for x, exp in zip(sizes, b))
    vectors = projected_unit_vectors(n, edges)
    actual = sum((-1) ** (d - k) * comb(d, k) *
                 lattice_count(edges, vectors, [k * x for x in sizes])
                 for k in range(d + 1))
    if actual != formula:
        raise AssertionError((edges, sizes, actual, formula))


if __name__ == "__main__":
    seen = 0
    for h in (1, 2, 3):
        for n in range(h, 8):
            for word in product(range(h), repeat=n):
                if word[0] == 0 and len(set(word)) == h:
                    check_levels(word)
                    seen += 1
    fig8 = check_levels((0, 1, 0, 1))
    if [sum(v for k, v in fig8.items() if sum(k) == i) for i in range(3)] != [1, 3, 1]:
        raise AssertionError(fig8)
    print(f"Passed {seen} word checks, including the figure-eight coefficients")
    checks = 0
    for word in [(0,), (0, 0), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 2, 0, 2), (0, 1, 0, 1, 0)]:
        for sizes in product((1, 2), repeat=max(word) + 2):
            check_volume(len(word), arcs(word), sizes)
            checks += 1
    # A class may also be the union of several cycles.
    grouped = [(u, v, c % 2) for u, v, c in arcs((0, 1, 0, 1))]
    for sizes in [(1, 1), (2, 1), (1, 2)]:
        check_volume(4, grouped, sizes)
        checks += 1
    print(f"Passed {checks} independent normalized-volume comparisons")
