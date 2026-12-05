"""Compare ternary offset obstructions with direct enumeration of physical signs."""

from itertools import product


def bridge_edges(edges):
    """An edge is a bridge if deleting its individual copy separates its ends."""
    result = []
    for omitted, (first, last) in enumerate(edges):
        seen = {first}
        while True:
            before = len(seen)
            for index, (u, v) in enumerate(edges):
                if index != omitted and (u in seen or v in seen):
                    seen.update((u, v))
            if len(seen) == before:
                break
        if last not in seen:
            result.append(omitted)
    return result


def check_fixture(order, edges, signs, cycles):
    # Switching any one edge variable lets its first coefficient be normalized to 1.
    bad = set(product(range(3), repeat=order))
    local_signs = tuple(product((1, -1), repeat=order))
    for values in product((1, -1), repeat=len(edges)):
        totals = [0] * order
        for (u, v), coefficient, value in zip(edges, signs, values):
            totals[u] += value
            totals[v] += coefficient * value
        for targets in local_signs:
            offset = tuple((target - total) % 3 for target, total in zip(targets, totals))
            bad.discard(offset)
        if not bad:
            break

    predicted = set()
    bridges = bridge_edges(edges)
    if all(sum(signs[i] == -1 for i in cycle) % 2 for cycle in cycles):
        for values in product((1, -1), repeat=len(bridges)):
            offset = [0] * order
            for edge, value in zip(bridges, values):
                u, v = edges[edge]
                offset[u] += value
                offset[v] -= signs[edge] * value
            predicted.add(tuple(v % 3 for v in offset))
        assert len(predicted) == 2 ** len(bridges)
    assert bad == predicted, (edges, signs, bad ^ predicted)
    return 3 ** order, len(bad)


def main():
    fixtures = [
        (1, [], []),
        (2, [(0, 1)], []),
        (4, [(0, 1), (0, 2), (0, 3)], []),
        (3, [(0, 1), (1, 2), (2, 0)], [(0, 1, 2)]),
        (4, [(0, 1), (0, 1), (1, 2), (2, 3)], [(0, 1)]),
        (5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)], [(0, 1, 2), (3, 4, 5)]),
        (5, [(0, 1), (0, 1), (1, 2), (2, 3), (3, 4), (4, 2)], [(0, 1), (3, 4, 5)]),
        (4, [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)], [(0, 1, 2), (0, 3, 4), (1, 2, 3, 4)]),
    ]
    tested = missed = 0
    for order, edges, cycles in fixtures:
        for signs in product((1, -1), repeat=len(edges)):
            count, bad = check_fixture(order, edges, signs, cycles)
            tested += count
            missed += bad
    print(f"{tested:,} signed coefficient/offset combinations, {missed:,} exact obstructing offsets")


if __name__ == "__main__":
    main()
