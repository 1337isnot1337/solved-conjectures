"""Check the physical weighted links against the independent quadratic representation."""

from collections import Counter, defaultdict, deque
from itertools import product
from random import Random

from verify_magnitude_cut_matchings import graph_data
from verify_quadratic_incidence_lists import list_graph


def check_list(edges, data, blocked):
    bags = list(range(len(blocked)))
    for e, (v, w) in enumerate(edges):
        if e not in (blocked[v], blocked[w]):
            old, new = bags[v], bags[w]
            bags = [new if b == old else b for b in bags]
    vertices = set(bags)
    count = len(vertices)
    links = Counter()
    passive = Counter()
    for e, (v, w) in enumerate(edges):
        owners = [i for i in (v, w) if blocked[i] == e]
        if len(owners) == 1:
            other = v if owners[0] == w else w
            passive[bags[other]] += 1
        if bags[v] != bags[w]:
            a, b = sorted((bags[v], bags[w]))
            assert owners
            key = (a, b, e if len(owners) == 2 else -1)
            links[key] += 1
    assert all(x <= 2 for x in passive.values())
    assert all(w <= 4 for w in links.values())
    rank = len(links) - count + 1
    _, independent = list_graph(edges, blocked, data[4])
    assert len(independent) == rank

    # Delete degree-one vertices without combining distinct parallel links.
    incident = defaultdict(set)
    for key in links:
        a, b, _ = key
        incident[a].add(key)
        incident[b].add(key)
    remaining = set(vertices)
    queue = deque(v for v in vertices if len(incident[v]) <= 1)
    while queue:
        v = queue.popleft()
        if v not in remaining:
            continue
        remaining.remove(v)
        for key in incident[v]:
            a, b, _ = key
            w = a if b == v else b
            incident[w].remove(key)
            if len(incident[w]) <= 1:
                queue.append(w)
        incident[v].clear()
    if rank == 0:
        assert count <= 4 and not remaining
    else:
        core_edges = set().union(*(incident[v] for v in remaining))
        weak = sum(links[key] <= 2 for key in core_edges)
        assert weak <= (5 if rank == 1 else 15 * (rank - 1))
        assert count <= 3 * len(remaining)
        assert len(remaining) <= (15 if rank == 1 else 42 * (rank - 1))
    return rank


def main():
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen += [(i, 5 + i) for i in range(5)]
    petersen += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    heawood = [(i, 7 + (i + j) % 7) for i in range(7) for j in (0, 1, 3)]
    rng = Random(362)
    for name, edges in (("Petersen", petersen), ("Heawood", heawood)):
        data = graph_data(edges)
        options = [[e for _, e in neighbors] for neighbors in data[0]]
        if name == "Petersen":
            lists = product(*options)
        else:
            lists = [tuple(rng.choice(site) for site in options) for _ in range(2000)]
        ranks = Counter(check_list(edges, data, blocked) for blocked in lists)
        print(name, sum(ranks.values()), "lists, ranks", sorted(ranks))


if __name__ == "__main__":
    main()
