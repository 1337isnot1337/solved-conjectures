"""Replay physical orientations and degree-two Fourier collisions in a mixed remainder."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from verify_quartic_parity_responses import edges, quartic_example, spanning_tree, verify_characters


def mixed_graph():
    ordinary = quartic_example()
    owners = set(range(len(ordinary)))
    removed = []
    occupied = set()
    for u, v in edges(ordinary, owners):
        if u in occupied or v in occupied:
            continue
        removed.append((u, v))
        occupied.update({u, v} | ordinary[u] | ordinary[v])
        if len(removed) == 5:
            break
    assert len(removed) == 5
    for u, v in removed:
        ordinary[u].remove(v)
        ordinary[v].remove(u)
    graph = [row.copy() for row in ordinary]
    for bank in zip(*removed):
        d = len(graph)
        graph.append(set(bank))
        for u in bank:
            graph[u].add(d)
    assert all(len(graph[u]) == 4 for u in owners)
    return ordinary, graph, owners


def check_conditional_characters(graph, pin):
    sites = set(range(len(graph))) - {pin}
    order, parent = spanning_tree(graph, sites)
    tree = {tuple(sorted((v, parent[v]))) for v in order[1:]}
    native = edges(graph, sites)
    frequencies = {}
    remainder = Counter()
    for i, e in enumerate(e for e in native if e not in tree):
        frequencies[e] = 1 << i
        for u in e:
            remainder[u] ^= 1 << i
    for u in reversed(order[1:]):
        frequencies[tuple(sorted((u, parent[u])))] = remainder[u]
        remainder[parent[u]] ^= remainder[u]
    by_character = defaultdict(list)
    for e in native:
        by_character[frequencies[e]].append(e)
    assert 0 not in by_character
    weak = set()
    for group in by_character.values():
        if len(group) != 1:
            assert len(group) == 2
            z, = set(group[0]) & set(group[1])
            assert len(graph[z] & sites) == 2
            weak.add(z)
    assert weak == {z for z in sites if len(graph[z] & sites) == 2}
    return weak


def fill_site(graph, oriented, u, target):
    previous = sum((u, v) in oriented for v in graph[u])
    free = sorted(v for v in graph[u] if (u, v) not in oriented and (v, u) not in oriented)
    if not previous <= target <= previous + len(free):
        return False
    for i, v in enumerate(free):
        oriented.add((u, v) if i < target - previous else (v, u))
    return True


def complete(graph, owners, pins, selected, coherent=None):
    # Set exact outdegrees at the pinned owners before setting degree-five parities.
    fixed = set(pins)
    defects = set(range(len(graph))) - owners
    assert all(len(graph[d] & fixed) <= 2 for d in defects)
    interior = edges(graph, fixed)
    selected_neighbors = sorted(graph[selected] & fixed)
    for signs in product((False, True), repeat=len(interior)):
        partial = {e if direct else e[::-1] for e, direct in zip(interior, signs)}
        for order in (selected_neighbors, selected_neighbors[::-1]):
            oriented = partial.copy()
            if len(order) == 2:
                oriented.update({(order[0], selected), (selected, order[1])})
            if all(fill_site(graph, oriented, u, 1 if sign == -1 else 3) for u, sign in pins.items()):
                break
        else:
            continue
        break
    else:
        raise AssertionError('pinned owners did not accept their physical orientations')
    if coherent is not None:
        z, t = coherent
        assert selected in graph[z] and not (graph[selected] & fixed)
        oriented.add((selected, z) if (z, t) in oriented else (z, selected))
    targets = 0
    for d in sorted(defects - {selected}):
        for target in (1, 4):
            if fill_site(graph, oriented, d, target):
                targets += target
                break
        else:
            raise AssertionError('no conserving defect orientation')
    total = sum(map(len, graph)) // 2
    parity = (total - targets - len(owners)) % 2
    assert fill_site(graph, oriented, selected, 1 if parity else 4)
    rest = owners - fixed
    order, parent = spanning_tree(graph, rest)
    tree = {tuple(sorted((u, parent[u]))) for u in order[1:]}
    oriented.update(set(edges(graph, rest)) - tree)
    for u in reversed(order[1:]):
        count = sum((u, v) in oriented for v in graph[u])
        oriented.add((parent[u], u) if count % 2 else (u, parent[u]))
    for u, row in enumerate(graph):
        assert all(((u, v) in oriented) != ((v, u) in oriented) for v in row)
        leg = (len(row) - 2*sum((u, v) in oriented for v in row)) % 3
        assert bool(leg) == (u in owners)
        assert u not in fixed or leg == pins[u] % 3
    if coherent is not None:
        z, t = coherent
        free = graph[z] - {t, selected}
        assert len(free) == 2 and len({(z, v) in oriented for v in free}) == 1


def defect_parities(graph, nonzero_cycle, rng):
    # Independently enumerate the defect-edge orientations, leaving only owner
    # incidences free. Both sums of outdegree parities must be physically possible.
    native = edges(graph, set(range(len(graph))))
    sockets = [5 - len(row) for row in graph]
    feasible = 0
    for _ in range(75):
        bank = rng.sample([u for u, k in enumerate(sockets) if k], min(5, sum(bool(k) for k in sockets)))
        pins = {u: [rng.choice((-1, 1))] for u in bank}
        twice = next((u for u in bank if sockets[u] >= 2), None)
        if twice is not None:
            # A doubly pinned cycle site uses coherent signs. A nonisolated
            # forest site may take either pin, since some other leaf corrects parity.
            pins[twice].append(pins[twice][0] if twice in nonzero_cycle else rng.choice((-1, 1)))
        attainable = set()
        for signs in product((False, True), repeat=len(native)):
            out = [sum(x == 1 for x in pins.get(u, ())) for u in range(len(graph))]
            for (u, v), positive in zip(native, signs):
                out[u if positive else v] += 1
            parity = {0}
            for u, already in enumerate(out):
                free = sockets[u] - len(pins.get(u, ()))
                targets = [q for q in (1, 4) if already <= q <= already + free]
                parity = {(bit + q) % 2 for bit in parity for q in targets}
                if not parity:
                    break
            attainable.update(parity)
            if len(attainable) == 2:
                break
        assert attainable == {0, 1}, (graph, pins)
        feasible += 1
    return feasible


def joined_graph(size, pairs):
    graph = [set() for _ in range(size)]
    for u, v in pairs:
        graph[u].add(v)
        graph[v].add(u)
    return graph


if __name__ == '__main__':
    ordinary, graph, owners = mixed_graph()
    pairs = verify_characters(ordinary, set())
    weak_count = 0
    for t in sorted(owners):
        for z in check_conditional_characters(ordinary, t):
            d, = graph[z] - owners
            for sign in (-1, 1):
                complete(graph, owners, {t: sign}, d, (z, t))
                weak_count += 1
    assert all((2*z-x-y) % 3 for x, z, y in product((0, 1), repeat=3) if len({x, y, z}) > 1)
    rng = Random(375)
    completions = 0
    for _ in range(20):
        d = rng.choice(sorted(set(range(len(graph))) - owners))
        pinned = rng.sample(sorted(graph[d]), 2)
        free_owners = {u for u in owners if graph[u] <= owners}
        pinned += rng.sample(sorted(free_owners), 4)
        for signs in product((-1, 1), repeat=6):
            complete(graph, owners, dict(zip(pinned, signs)), d)
            completions += 1
    print(f'{pairs} noncolliding quadratic character terms and {weak_count} coherent degree-two tests passed')
    print(f'{completions} physical six-pin orientations passed with a free degree-five parity choice')
    path = joined_graph(12, [(i, i + 1) for i in range(11)])
    star = joined_graph(6, [(0, i) for i in range(1, 6)])
    ring = joined_graph(13, [(i, (i + 1) % 9) for i in range(9)] + [(0, 9), (0, 10), (0, 11), (4, 12)])
    trials = sum(defect_parities(g, c, rng) for g, c in ((path, set()), (star, set()), (ring, set(range(9)))))
    print(f'{trials} six-pin defect-forest and unicyclic networks attain both total outdegree parities')
