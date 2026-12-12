"""Finite checks for the Heawood fragment and Heawood vertex-sum argument."""

from collections import Counter, defaultdict
from itertools import combinations, permutations


# Point p and line l are incident when p is orthogonal to l - 7 over F_2.
points = range(1, 8)
lines = range(8, 15)
incidences = {(p, l) for p in points for l in lines if (p & (l - 7)).bit_count() % 2 == 0}


def check_matchings():
    through = Counter()
    signs = Counter()
    for image in permutations(lines):
        matching = set(zip(points, image))
        if matching <= incidences:
            through.update(matching)
            inversions = sum(a > b for a, b in combinations(image, 2))
            signs[(-1) ** inversions] += 1
    assert len(through) == len(incidences) == 21 and set(through.values()) == {8}
    assert sorted(signs.values()) == [24]
    print("Heawood graph: 24 perfect matchings of one sign, 8 per edge")


def adjacency(edges):
    graph = defaultdict(set)
    for u, v in edges:
        assert u != v
        graph[u].add(v)
        graph[v].add(u)
    return graph


def octagons(graph):
    def extend(path):
        if len(path) == 8:
            if path[0] in graph[path[-1]] and path[1] < path[-1]:
                yield path
            return
        for v in graph[path[-1]]:
            if v > path[0] and v not in path:
                yield from extend(path + [v])

    for start in graph:
        yield from extend([start])


def check_projections():
    # Delete point 7. Side injections amount to identifying some distinct
    # lines with some distinct nonincident points, without any further merges.
    fragment = {(p, l) for p, l in incidences if p != 7}
    cycles = list(octagons(adjacency(fragment)))
    assert len(cycles) == 9
    total = 0
    retained = Counter()
    for count in range(7):
        for sources in combinations(range(1, 7), count):
            for targets in permutations(lines, count):
                if any(pair in fragment for pair in zip(sources, targets)):
                    continue
                total += 1
                label = dict(zip(targets, sources))
                graph = adjacency((p, label.get(l, l)) for p, l in fragment)
                if any(len(graph[u] & graph[v]) >= 2 for u, v in combinations(graph, 2)):
                    continue
                surviving = sum(len({label.get(v, v) for v in path}) == 8 for path in cycles)
                retained[surviving] += 1
    assert (total, retained.total(), min(retained)) == (3905, 59, 3)
    print(f"Heawood fragment: {total} projections, {retained.total()} square-free")
    print("Surviving labelled octagons among square-free projections:", dict(sorted(retained.items())))


if __name__ == "__main__":
    check_matchings()
    check_projections()
