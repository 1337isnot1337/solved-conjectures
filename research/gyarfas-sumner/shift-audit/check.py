"""Finite checks of the two reductions in PROOF.md. Standard library only."""

from itertools import combinations, product


def check_dimensions():
    # Compare the two arc relations on every tuple pair. An induced
    # embedding restricts to every vertex subset and allows edge deletion.
    pairs = 0
    for dimension in range(2, 9):
        vertices = list(combinations(range(8), dimension))
        ranks = {x: i for i, x in enumerate(combinations(range(8), dimension - 1))}
        image = {v: (ranks[v[:-1]], ranks[v[1:]]) for v in vertices}
        assert len(set(image.values())) == len(vertices)
        assert all(x < y for x, y in image.values())
        for v, w in product(vertices, repeat=2):
            original = all(v[i] == w[i - 1] for i in range(1, dimension))
            assert original == (image[v][1] == image[w][0])
            pairs += 1
    return pairs


def check_depths(height, extra):
    # At depth i the compulsory parent arc starts at i-1. Duplicate
    # copies of this arc do not change the simple depth graph.
    choices = [
        [s for j in range(extra + 1) for s in combinations(range(i - 1), j)]
        for i in range(1, height + 1)
    ]
    count = 0
    skips = 0
    for options in product(*choices):
        incoming = [()] + [s + (i,) for i, s in enumerate(options)]
        # Enumerate every directed path ending at the top depth.
        paths = [[] for _ in range(height + 1)]
        paths[height] = [(height,)]
        for j in reversed(range(1, height + 1)):
            for i in incoming[j]:
                paths[i].extend((i,) + p for p in paths[j])
        assert all(paths)
        distances = [min(map(len, ps)) - 1 for ps in paths]
        for h in range(1, height + 1):
            capacity = sum((extra + 1) ** i for i in range(h))
            assert sum(d < h for d in distances) <= capacity
            if capacity <= height:
                assert max(distances) >= h
        for ps, distance in zip(paths, distances):
            for p in ps:
                if len(p) == distance + 1:
                    for i, j in combinations(range(len(p)), 2):
                        assert (p[i] in incoming[p[j]]) == (j == i + 1)
                    skips += int(p[-1] - p[0] > distance)
        count += 1
    return count, skips


if __name__ == "__main__":
    print("ordered tuple pairs", check_dimensions())
    for height, extra in [(6, 0), (8, 1), (6, 2)]:
        graphs, skipped = check_depths(height, extra)
        print("height", height, "extra colors", extra, "graphs", graphs,
              "shortest paths skipping levels", skipped)
