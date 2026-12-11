"""Finite cross-checks for the boundary and interval proofs. No dependencies."""

from collections import Counter
from itertools import combinations


def positions(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def differences(points):
    return {y - x for x, y in combinations(points, 2)}


def boundary_counts(width):
    """Count anchored outputs by minimum cost with height bound four."""
    counts = Counter()
    for header in range(1 << (width - 1), 1 << width):
        def row(source, marker):
            return (1 << marker) | (header >> source)

        generators = [(row(i, i), 0) for i in range(width)]
        for a in range(width):
            h = min(a, width - 1 - a, 4)
            for mask in range(1, 1 << h):
                output = 0
                for i in positions(mask << 1):
                    output |= row(a - i, a + i)
                generators.append((output, mask.bit_length()))

        best = {0: 0}
        for mask, cost in generators:
            for previous, total in list(best.items()):
                new = mask | previous
                if new not in best or total + cost < best[new]:
                    best[new] = total + cost
        counts.update(best.values())
    return tuple(counts[j] for j in range(9))


def cycles(size, selected, two_hubs):
    """Enumerate simple cycles directly, starting at their smallest vertex."""
    graph = [set() for _ in range(size + (3 if two_hubs else 1))]

    def edge(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for i in range(1, size):
        edge(i - 1, i)
    if two_hubs:
        edge(size, size + 2)
        edge(size + 1, size + 2)
    for i in selected:
        edge(i, size + (i % 2 if two_hubs else 0))

    lengths = set()

    def walk(start, v, visited):
        for w in graph[v]:
            if w == start and len(visited) >= 3:
                lengths.add(len(visited))
            if w > start and w not in visited:
                walk(start, w, visited | {w})

    for start in range(size):
        walk(start, start, {start})
    return lengths


def check_hubs(size, points, delta):
    assert cycles(size, points, False) == {d + 2 for d in delta}
    lengths = cycles(size, points, True)
    output = {k - (4 if k % 2 else 2) for k in lengths}
    assert delta <= output
    assert all(d % 2 == 0 for d in output - delta)
    if len(points) < 2:
        assert not output
        return
    span = points[-1] - points[0]
    assert max(output) <= span + 1
    parity = Counter(i % 2 for i in points)
    if min(parity[0], parity[1]) < 2:
        assert output == delta
    translated = {i - points[0] for i in points}
    for x in translated:
        if x % 2 and any(y > x and y + 1 in translated for y in translated):
            assert x + 3 in output


def main():
    # Botsford, Decorated hub graphs, Appendix B, Tables 8 and 9.
    rows = [
        (4, 0, 0, 0, 0, 0, 0, 0, 0),
        (16, 3, 0, 0, 0, 0, 0, 0, 0),
        (40, 13, 0, 0, 0, 0, 0, 0, 0),
        (148, 48, 9, 0, 0, 0, 0, 0, 0),
        (404, 242, 60, 11, 0, 0, 0, 0, 0),
        (1412, 857, 246, 42, 1, 0, 0, 0, 0),
        (3948, 3160, 1328, 546, 60, 50, 10, 0, 0),
        (13304, 10511, 4519, 1635, 327, 42, 8, 0, 0),
    ]
    for width, expected in enumerate(rows, start=2):
        assert boundary_counts(width) == expected, width
    print("Decorated counts agree at widths 2 through 9, costs 0 through 8.")

    # OEIS A067247, starting at 1.
    expected_counts = [1, 2, 4, 6, 10, 16, 25, 39, 63, 99, 158, 253, 402, 639, 1021]
    for size, expected in enumerate(expected_counts, start=1):
        outputs = set()
        for mask in range(1 << size):
            points = positions(mask)
            delta = differences(points)
            outputs.add(frozenset(delta))
            if size <= 10:
                check_hubs(size, points, delta)
        assert len(outputs) == expected, size
    print("Interval counts agree through 15 positions.")
    print("One- and two-hub cycle checks passed for all path sizes 1 through 10.")


if __name__ == "__main__":
    main()
