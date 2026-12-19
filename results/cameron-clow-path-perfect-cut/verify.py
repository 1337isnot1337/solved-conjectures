"""Finite checks of two steps in the written path-perfectness proof."""

from itertools import combinations


def crossing_checks():
    """Take one crossing edge (n-1, 0) by rotation. Put the detour at n."""
    count = 0
    for n in range(8, 14):
        vertices = set(range(n + 1))
        for h in range(4, n // 2 + 1):
            # Both endpoints of the crossing edge are connectors.
            # Neither is a successor. Zero can be a contact.
            for contacts in combinations(range(n - 2), h):
                if any(a + 1 == b for a, b in zip(contacts, contacts[1:])):
                    continue
                for i, j in combinations(contacts, 2):
                    graph = {frozenset((a, (a + 1) % n)) for a in range(n)}
                    graph.update(map(frozenset, [(i, n), (n, j),
                                                 (n - 1, i + 1), (0, j + 1)]))
                    walk = [*range(i + 1), n, *range(j, i, -1), *range(n - 1, j, -1)]
                    if len(walk) != len(vertices) or set(walk) != vertices:
                        raise ValueError((contacts, walk))
                    for a, b in zip(walk, walk[1:] + walk[:1]):
                        if frozenset((a, b)) not in graph:
                            raise ValueError((a, b, walk))
                    count += 1
    return count


def partitions(n, k):
    """All unlabeled partitions into k nonempty classes."""
    if n == k:
        yield tuple(1 << i for i in range(n))
    elif k == 1:
        yield ((1 << n) - 1,)
    else:
        last = 1 << (n - 1)
        for p in partitions(n - 1, k - 1):
            yield p + (last,)
        for p in partitions(n - 1, k):
            for i, block in enumerate(p):
                yield p[:i] + (block | last,) + p[i + 1:]


def root_checks(n, k, m):
    # Demand one. Grant each root every class contained in its pair,
    # including the pair itself even if no common nonneighbor exists.
    colors = list(partitions(n, k))
    bits = [1 << i for i in range(n)]
    pairs = [x | y for x, y in combinations(bits, 2)]
    count = best = 0
    for roots in combinations(pairs, m):
        if any(sum(bool(x & pair) for pair in roots) > 2 for x in bits):
            continue
        for p in colors:
            supported = sum(any(c & pair == c for c in p) for pair in roots)
            if supported >= m - 1:
                raise ValueError((roots, p))
            best = max(best, supported)
            count += 1
    return count, best


if __name__ == "__main__":
    print("Crossing detours checked", crossing_checks())
    for case in [(5, 2, 4), (6, 3, 6)]:
        count, best = root_checks(*case)
        if count == 0 or best != case[-1] - 2:
            raise ValueError((case, count, best))
        print(case, "partitions with exception sets", count, "maximum support", best)
