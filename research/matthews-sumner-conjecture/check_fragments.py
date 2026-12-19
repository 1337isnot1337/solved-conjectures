"""Direct finite examples for FOUR-EDGE-CUT.md, without using its reductions."""

from itertools import combinations

from verify import vertex_sets_of_paths


def check_fragment(edges):
    adjacency = {}
    for u, v in edges:
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    terminals = sorted(v for v, neighbors in adjacency.items() if len(neighbors) == 2)
    assert len(terminals) == 4 and all(len(row) in (2, 3) for row in adjacency.values())
    all_terminals = sum(1 << v for v in terminals)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]

    def dominates(visited):
        return all(visited & edge for edge in edge_masks)

    paths = {
        pair: vertex_sets_of_paths(adjacency, *pair)
        for pair in combinations(terminals, 2)
    }
    pairings = 0
    deficient = set()
    for (a, b), masks in paths.items():
        if a == terminals[0]:
            other = tuple(v for v in terminals if v not in (a, b))
            if any(not left & right and dominates(left | right)
                   for left in masks for right in paths[other]):
                pairings += 1
        covers = {mask & all_terminals for mask in masks if dominates(mask)}
        for third in terminals:
            assert any(mask & (1 << third) for mask in covers), (edges, a, b, third)
        if all_terminals not in covers:
            assert a not in deficient and b not in deficient, (edges, a, b)
            deficient.update((a, b))
    assert pairings >= 2, edges


def generalized_petersen(n, step):
    return (
        [(i, (i + 1) % n) for i in range(n)]
        + [(i, i + n) for i in range(n)]
        + [(n + i, n + (i + step) % n) for i in range(n)]
    )


def main():
    graphs = {
        "K3,3": [(i, j) for i in range(3) for j in range(3, 6)],
        "cube": generalized_petersen(4, 1),
        "Petersen": generalized_petersen(5, 2),
        "pentagonal prism": generalized_petersen(5, 1),
        "Heawood": [(i, 7 + (i + j) % 7) for i in range(7) for j in (0, 1, 3)],
    }
    for name, edges in graphs.items():
        for a, b in edges:
            check_fragment([edge for edge in edges if a not in edge and b not in edge])
        count = 0
        for first, second in combinations(edges, 2):
            if set(first).isdisjoint(second):
                check_fragment([edge for edge in edges if edge not in (first, second)])
                count += 1
        print(f"{name}: {len(edges)} vertex-pair and {count} edge-pair deletions passed.")


if __name__ == "__main__":
    main()
