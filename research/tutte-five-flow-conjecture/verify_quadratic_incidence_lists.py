"""Compare the quadratic sign test against direct enumeration of F5 flows."""

from collections import Counter
from itertools import combinations, product
from random import Random

from verify_magnitude_cut_matchings import graph_data, reduce_vector, xor_basis


def span(generators):
    elements = [0]
    for v in generators:
        elements += [x ^ v for x in elements]
    return elements


def physical_marks(edges, data):
    adj, parent, order, chords, _ = data
    result = Counter()
    for inputs in product(range(1, 5), repeat=len(chords)):
        flow = [0] * len(edges)
        balance = [0] * len(adj)
        for e, value in zip(chords, inputs):
            u, v = edges[e]
            flow[e] = value
            balance[u] += value
            balance[v] -= value
        for v in reversed(order[1:]):
            u, e = parent[v]
            flow[e] = balance[v] * (1 if edges[e][1] == v else -1) % 5
            balance[u] += balance[v]
        if 0 in flow:
            continue
        marks = []
        for v, neighbors in enumerate(adj):
            outward = [(flow[e] if edges[e][0] == v else -flow[e]) % 5
                       for _, e in neighbors]
            assert sum(outward) % 5 == 0
            marks.append(next(e for (_, e), z in zip(neighbors, outward)
                              if outward.count(z) == 1))
        result[tuple(marks)] += 1
    return result


def list_graph(edges, blocked, signatures):
    n = len(blocked)
    bags = list(range(n))
    owners = [[] for _ in edges]
    for v, e in enumerate(blocked):
        owners[e].append(v)
    for (a, b), indices in zip(edges, owners):
        if not indices:
            old, new = bags[a], bags[b]
            bags = [new if part == old else part for part in bags]
    nodes = sorted(set(bags))
    stars = {v: 0 for v in nodes}
    classes = {}
    for e, ((a, b), indices) in enumerate(zip(edges, owners)):
        a, b = bags[a], bags[b]
        if len(indices) == 1:
            links = [(a, b, indices[0])]
        elif len(indices) == 2:
            midpoint = n + e
            stars[midpoint] = 0
            left, right = edges[e]
            links = [(a, midpoint, left), (midpoint, b, right)]
        else:
            continue
        for i, j, index in links:
            if i != j:
                key = tuple(sorted((i, j)))
                stars[i] ^= 1 << index
                stars[j] ^= 1 << index
                classes[key] = classes.get(key, 0) ^ (1 << index)
    root = nodes[0]
    cut_basis = [star for v, star in stars.items() if v != root]

    def image(mask):
        result = 0
        for v, e in enumerate(blocked):
            if mask & (1 << v):
                result ^= signatures[e]
        return result

    assert all(image(cut) == 0 for cut in cut_basis)
    quotient = xor_basis(image(mask) for mask in classes.values())
    assert len(quotient) == len(classes) - len(stars) + 1
    return cut_basis, quotient


def quadratic_sum(function, generators):
    """Eliminate a nonsingular pair, or sum a remaining affine function."""
    q0 = function(0)

    def polar(u, v):
        return function(u ^ v) ^ function(u) ^ function(v) ^ q0

    vectors = list(generators)
    factor = 1
    while vectors:
        pair = next(((u, v) for u, v in combinations(vectors, 2) if polar(u, v)), None)
        if pair is None:
            if any(function(u) != q0 for u in vectors):
                return 0
            factor *= 1 << len(vectors)
            break
        u, v = pair
        factor *= -2 if (function(u) ^ q0) and (function(v) ^ q0) else 2
        vectors = [z ^ (v if polar(z, u) else 0) ^ (u if polar(z, v) else 0)
                   for z in vectors if z != u and z != v]
    return -factor if q0 else factor


def residual(edges, data, choices, mask):
    adj, parent, order, chords, _ = data
    marks = [options[(mask >> v) & 1] if len(options) == 2 else options[0]
             for v, options in enumerate(choices)]
    delta = [2 + (marks[v] == e) - (marks[u] == e) for e, (u, v) in enumerate(edges)]
    potential = [0] * len(adj)
    for v in order[1:]:
        u, e = parent[v]
        potential[v] = potential[u] + delta[e] * (1 if edges[e][0] == u else -1)
    return tuple((delta[e] + potential[edges[e][0]] - potential[edges[e][1]]) % 4
                 for e in chords)


def bag_count(edges, data, choices):
    """Count all one- or two-incidence lists by conditioning only on old bags."""
    adj = data[0]
    owners = [[] for _ in edges]
    baseline = [options[0] for options in choices]
    delta = [(baseline[u] == e) ^ (baseline[v] == e)
             for e, (u, v) in enumerate(edges)]
    for v, options in enumerate(choices):
        if len(options) == 2:
            e = next(e for _, e in adj[v] if e not in options)
            owners[e].append(v)
    bag = {}
    phase = {}
    components = 0
    for root in range(len(adj)):
        if root in bag:
            continue
        bag[root], phase[root] = components, 0
        components += 1
        queue = [root]
        for v in queue:
            for w, e in adj[v]:
                if owners[e]:
                    continue
                value = phase[v] ^ delta[e]
                if w not in bag:
                    bag[w], phase[w] = bag[v], value
                    queue.append(w)
                elif phase[w] != value:
                    return 0

    def half(mask):
        row = residual(edges, data, choices, mask)
        assert all(z % 2 == 0 for z in row)
        return sum((z // 2) << i for i, z in enumerate(row))

    total = 0
    for state in range(0, 1 << components, 2):
        x = 0
        pairs = []
        for e, (u, v) in enumerate(edges):
            if owners[e]:
                bit = (delta[e] ^ phase[u] ^ phase[v] ^
                       ((state >> bag[u]) & 1) ^ ((state >> bag[v]) & 1))
                x |= bit << owners[e][0]
            if len(owners[e]) == 2:
                pairs.append((1 << u) | (1 << v))
        target = half(x)
        basis = xor_basis(half(x ^ pair) ^ target for pair in pairs)
        if not reduce_vector(target, basis):
            total += 1 << (len(pairs) - len(basis))
    return 4 * total


def validate(edges, data, blocked, expected):
    adj, parent, order, chords, signatures = data
    choices = [[e for _, e in inc if e != banned] for inc, banned in zip(adj, blocked)]
    assert bag_count(edges, data, choices) == expected
    cut_basis, quotient = list_graph(edges, blocked, signatures)

    lifts = {}
    for mask in range(1 << len(adj)):
        row = residual(edges, data, choices, mask)
        if all(z % 2 == 0 for z in row):
            lifts[mask] = sum((z // 2) << i for i, z in enumerate(row))
    if not lifts:
        assert expected == 0
        return "parity"
    first = next(iter(lifts))
    assert set(lifts) == {first ^ t for t in span(cut_basis)}
    feasible = [t for t, q in lifts.items() if not reduce_vector(q, quotient)]
    if not feasible:
        assert expected == 0
        return "affine"
    first = feasible[0]
    directions = xor_basis(t ^ first for t in feasible).values()
    assert len(feasible) == 1 << len(directions)
    characters = span(1 << (i - 1) for i in quotient)
    total = sum(quadratic_sum(
        lambda t: (character & lifts[first ^ t]).bit_count() % 2, directions)
        for character in characters)
    assert 4 * total == expected * len(characters)
    return "quadratic" if not expected else "physical"


def check_independent_pins(edges, data):
    sites = len(data[0])
    full = (1 << sites) - 1
    rank = len(data[3])
    cycle_ranks = []
    for chosen in range(full + 1):
        outside = [column for (u, v), column in zip(edges, data[4])
                   if not ((chosen >> u) & (chosen >> v) & 1)]
        cycle_ranks.append(rank - len(xor_basis(outside)))
    for pins in range(full + 1):
        if any((pins >> u) & (pins >> v) & 1 for u, v in edges):
            continue
        if all(((pins >> u) ^ (pins >> v)) & 1 for u, v in edges):
            continue  # exactly one whole side of a bipartite graph
        free = full ^ pins
        subset = free
        while True:
            assert cycle_ranks[pins | subset] <= subset.bit_count()
            if subset == 0:
                break
            subset = (subset - 1) & free


def check_hamiltonian_covers():
    for sheets in (1, 2, 7):
        matrix = ((4, 3, 3), (3, 1, 1), (3, 1, 1))
        retained = {1 * 3 + 2, 0 * 3 + 2, 0, 2 * 3, 2 * 3 + 1}
        cycle = {0, 1 * 3, 1 * 3 + 1, 2 * 3 + 1, 2 * 3 + 2, 2}
        networks = [[set() for _ in range(6 * sheets)] for _ in range(2)]
        for sheet, i, j in product(range(sheets), range(3), range(3)):
            e = 3 * i + j
            a = 6 * sheet + i
            b = 6 * ((sheet + (e == 0)) % sheets) + 3 + j
            if e not in retained:
                assert matrix[i][j] in (1, 3)
            for network, selected in zip(networks, (retained, cycle)):
                if e in selected:
                    network[a].add(b)
                    network[b].add(a)
        for network, size in zip(networks, (6, 6 * sheets)):
            seen = {0}
            queue = [0]
            for v in queue:
                for w in network[v] - seen:
                    seen.add(w)
                    queue.append(w)
            assert len(seen) == size


def main():
    check_hamiltonian_covers()
    rng = Random(362)
    graphs = {
        "dipole": [(0, 1)] * 3,
        "K4": list(combinations(range(4), 2)),
        "K3,3": list(product(range(3), range(3, 6))),
        "Petersen": [(i, (i + 1) % 5) for i in range(5)]
                    + [(i, i + 5) for i in range(5)]
                    + [(i + 5, (i + 2) % 5 + 5) for i in range(5)],
    }
    for name, edges in graphs.items():
        data = graph_data(edges)
        check_independent_pins(edges, data)
        marks = physical_marks(edges, data)
        sites = [[e for _, e in neighbors] for neighbors in data[0]]
        if name == "Petersen":
            lists = {tuple(rng.choice(options) for options in sites) for _ in range(64)}
            lists.add(tuple(5 + v % 5 for v in range(10)))
        else:
            lists = product(*sites)
        results = Counter()
        restricted = 0
        for blocked in lists:
            count = sum(m for pattern, m in marks.items()
                        if all(x != y for x, y in zip(blocked, pattern)))
            results[validate(edges, data, blocked, count)] += 1
            restricted += count
        if name != "Petersen":
            assert restricted == sum(marks.values()) * 2 ** len(sites)
        for _ in range(24):
            mixed = [rng.sample(options, rng.choice([1, 2])) for options in sites]
            expected = sum(m for pattern, m in marks.items()
                           if all(x in local for x, local in zip(pattern, mixed)))
            assert bag_count(edges, data, mixed) == expected
        print(name, "flows", sum(marks.values()), "lists", sum(results.values()), dict(results))


if __name__ == "__main__":
    main()
