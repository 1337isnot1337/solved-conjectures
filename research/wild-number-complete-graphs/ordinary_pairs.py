"""Direct replay of the two pairs in ordinary.md. Python 3.10 or later."""

from itertools import combinations, product

base = range(7)
x, y, z = 7, 8, 9
triangle = (7, 8, 6, 0, 5, 13, 6, 9, 11, 1, 4, 10, 2, 12, 3, 5, 4, 2, 3, 1, 0)
pairs = (
    ((9, 10, 7, 8, 12, 13, 11), (10, 8, 9, 7, 13, 11, 12)),
    ((9, 10, 7, 8, 13, 11, 12), (10, 8, 9, 7, 12, 13, 11)),
)


def misses(edges, vertices):
    """Apply the rootcount.md table to the retained base vertices."""
    by = {}
    doubles = []
    for e in combinations(vertices, 2):
        c = edges[e]
        if c not in by:
            by[c] = e
        elif by[c] is None:
            return True  # Triple
        else:
            doubles.append((set(e), set(by[c])))
            by[c] = None
    n = len(doubles)
    limits = (2, 1 + (n >= 7), 1, int(n >= 8), (n >= 7) + (n >= 9) - 1,
              int(n >= 9) - 1, int(n >= 10) - 1)
    for root in vertices:
        if root >= 7:
            continue
        rest = set(vertices) - {root}
        incident = [(a | b, b if root in a else a) for a, b in doubles if root in a | b]
        others = [a | b for a, b in doubles if root not in a | b]
        h = len(incident)
        narrow = 0
        for triple in combinations(rest, 3):
            if min(rest) not in triple:
                continue  # One orientation of each split
            side = set(triple)
            if any(len(m & side) in (0, 3) for m, _ in incident):
                continue
            j = sum(len(m & side) == 2 for m in others)
            if j <= limits[h]:
                return False
            if n == 6 and h == 4 and j == 0:
                w = sum(len(e & side) == 1 for _, e in incident)
                narrow += w == 1
                if w >= 2 or narrow >= 2:
                    return False
    return True


def replay(a, b):
    edges = dict(zip(combinations(base, 2), triangle, strict=True))
    edges[x, y] = 14
    for i in base:
        edges[i, x], edges[i, y] = a[i], b[i]
    allowed = [{14}]
    for i in range(1, 7):
        allowed.append(set(range(14)) - {c for e, c in edges.items() if i in e})
    totals = [0] * 4
    sixes = [list(combinations(v + (z,), 2)) for v in combinations(base, 5)]
    singles = [v + (z,) for v in combinations(base, 6)]
    joined = [v + (x, z) for v in combinations(base, 5)]
    for star in product(*allowed):
        if len(set(star)) != 7:
            continue
        totals[0] += 1
        for i, c in enumerate(star):
            edges[i, z] = c
        if any(len({edges[e] for e in s}) >= 14 for s in sixes):
            continue
        totals[1] += 1
        if not all(misses(edges, v) for v in singles):
            continue
        totals[2] += 1
        for c in set(range(7)) - set(star):
            edges[x, z] = c
            if all(misses(edges, v) for v in joined):
                totals[3] += 1
                break
    return totals


if __name__ == "__main__":
    for pair in pairs:
        counts = replay(*pair)
        print(*counts)
        assert counts == [17456, 10461, 1150, 0]
