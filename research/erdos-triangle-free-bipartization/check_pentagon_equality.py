"""Small exhaustive checks of the two equality criteria. Edge weights count once."""

from itertools import product


def check(parts, vary_path):
    """Vary every tip edge and optionally every path edge independently."""
    vertices = [(i, w) for i, group in enumerate(parts) for w in group]
    weights = tuple(map(sum, parts))
    total, a = sum(weights), weights[0]
    assert a == max(weights)
    edges = [
        (x, y, u * v, 0 in (i, j))
        for x, (i, u) in enumerate(vertices)
        for y, (j, v) in enumerate(vertices)
        if j == (i + 1) % 5
    ]
    edges.sort(key=lambda e: not e[3])
    tips = sum(tip for _, _, _, tip in edges)
    active = sum(1 << k for k, (_, _, w, _) in enumerate(edges) if w)
    tip_mask = (1 << tips) - 1
    path = active & ~tip_mask
    # Fix one colour by complementation. Record actual missed edge sets
    # independently of the proposed test on the two outer links.
    cuts = []
    for rest in product((0, 1), repeat=len(vertices) - 1):
        c = (0,) + rest
        missed = sum(1 << k for k, (x, y, _, _) in enumerate(edges) if c[x] == c[y])
        ends = [sum(w for (i, w), b in zip(vertices, c) if i == j and b == 0)
                for j in (1, 4)]
        cuts.append((missed, abs(ends[0] - ends[1])))

    def cost(mask):
        return sum(w for k, (_, _, w, _) in enumerate(edges) if mask & (1 << k))

    # Cache only edge sets actually visited.
    cache = {}
    tight = count = 0
    for mask in range(1 << (len(edges) if vary_path else tips)):
        present = mask if vary_path else mask | path
        best = None
        tip_test = True
        for missed, imbalance in cuts:
            left = missed & present
            right = left & tip_mask
            if left not in cache:
                cache[left] = cost(left)
            if right not in cache:
                cache[right] = cost(right)
            best = cache[left] if best is None else min(best, cache[left])
            tip_test &= 4 * cache[right] >= (total - a) * imbalance
        assert best <= min(w * weights[(i + 1) % 5] for i, w in enumerate(weights))
        assert 25 * best <= total**2 and 16 * best <= (total - a)**2
        balanced = len(set(weights)) == 1 and present & active == active
        assert (25 * best == total**2) == balanced
        criterion = len(set(weights[1:])) == 1 and present & path == path and tip_test
        assert (16 * best == (total - a)**2) == criterion
        count += 1
        tight += criterion
    print(parts, "graphs", count, "tight for class zero", tight)


if __name__ == "__main__":
    check(((1, 1), (1,), (1,), (1,), (1,)), True)
    check(((1, 1), (2,), (2,), (2,), (2,)), True)
    check(((3,), (1,), (2,), (2,), (3,)), True)
    check(((0, 1), (1,), (1,), (1,), (1,)), True)
    check(((1, 1, 1), (1, 1), (2,), (2,), (1, 1)), False)
