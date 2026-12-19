"""Check the six directed tournaments in wing-bound.md with exact arithmetic."""

from itertools import combinations, product

VERTICES = range(6)
EDGES = tuple(combinations(VERTICES, 2))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rows(omitted):
    """Orient the ten edges away from the omitted vertex's star, up to reversal."""
    indices = [j for j, e in enumerate(EDGES) if omitted not in e]
    for signs in product((-1, 1), repeat=len(indices) - 1):
        row = [0] * len(EDGES)
        degree = [0] * len(VERTICES)
        for j, sign in zip(indices, (1,) + signs):
            u, v = EDGES[j]
            row[j] = sign
            degree[u if sign == 1 else v] += 1
        if all(degree[i] == 2 for i in VERTICES if i != omitted):
            yield tuple(row)


def main():
    partial = [()]
    counts = []
    for i in VERTICES:
        options = tuple(rows(i))
        assert len(options) == 12
        partial = [
            p + (r,) for p in partial for r in options
            if all(dot(r, s) == 0 for s in p)
        ]
        counts.append(len(partial))
    print("Pairwise orthogonal prefixes:", counts)
    if counts != [12, 36, 66, 72, 24, 0]:
        raise AssertionError(counts)


if __name__ == "__main__":
    main()
