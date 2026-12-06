"""Check exact physical ternary responses and an order with a dispersed pin budget."""

from itertools import combinations_with_replacement, product
from random import Random


def small_physical_words():
    # Two hubs joined to the same four leaf sites. The first two legs are the
    # hub sockets; three consecutive legs then belong to each leaf site.
    words = set()
    for ordinary in product((0, 1), repeat=8):
        hub_out = (sum(ordinary[:4]), sum(ordinary[4:]))
        direct = [tuple(b for b in (0, 1) if value + b in (1, 4)) for value in hub_out]
        if not all(direct):
            continue
        leaf_choices = []
        for i in range(4):
            inward = 2 - ordinary[i] - ordinary[4+i]
            leaf_choices.append([row for row in product((0, 1), repeat=3) if inward + sum(row) in (1, 4)])
        for hub0, hub1, *leaves in product(*direct, *leaf_choices):
            bits = [hub0, hub1, *(b for row in leaves for b in row)]
            assert (2 * sum(bits) - 14) % 3 == 0
            words.add(sum(b << i for i, b in enumerate(bits)))
    return words


def check_words(words):
    checked = 0
    all_bits = (1 << 14) - 1
    for hubs in range(3):
        hub_mask = (1 << hubs) - 1
        for counts in combinations_with_replacement(range(4), 4):
            mask = hub_mask
            for i, r in enumerate(counts):
                mask |= ((1 << r) - 1) << (2 + 3*i)
            if mask in (0, all_bits):
                continue
            n = mask.bit_count()
            sums = {(2 * (w & mask).bit_count() - n) % 3 for w in words}
            assert sums == ({1, 2} if n in (1, 13) else {0, 1, 2})
            checked += 1
    # The two-hub four-leaf graph has no bridge. Each site can receive one
    # independent prescription, including simultaneously at all six sites.
    pins = sum(1 << i for i in (0, 1, 2, 5, 8, 11))
    assert len({w & pins for w in words}) == 64
    anchored = sum(1 << i for i in (2, 5, 8))
    groups = {}
    for w in words:
        groups.setdefault(w & anchored, []).append(w)
    assert len(groups) == 8
    # In each fiber, all nonconstant markings of the eleven unpinned legs
    # vary. After each new word remove any mark already known to vary.
    free_mask = all_bits ^ anchored
    conditional = 0
    for fiber in groups.values():
        marks = {m for m in range(all_bits + 1) if not (m & anchored) and m not in (0, free_mask)}
        conditional += len(marks)
        first = fiber[0]
        for w in fiber[1:]:
            marks = {m for m in marks if (m & w).bit_count() % 3 == (m & first).bit_count() % 3}
            if not marks:
                break
        assert not marks
    return checked, conditional


def sparse_graph():
    # Heawood graph with one further nonincident point-line edge. Its
    # minimum degree is three, so it has no 2-degenerate order.
    graph = [set() for _ in range(14)]
    for i in range(7):
        for point in (i, (i + 1) % 7, (i + 3) % 7):
            graph[point].add(i + 7)
            graph[i + 7].add(point)
    graph[0].add(8)
    graph[8].add(0)
    assert min(map(len, graph)) == 3 and max(map(len, graph)) == 4
    masks = [sum(1 << v for v in row) for row in graph]
    edge_counts = [0] * (1 << len(graph))
    for sites in range(1, len(edge_counts)):
        bit = sites & -sites
        rest = sites ^ bit
        edge_counts[sites] = edge_counts[rest] + (masks[bit.bit_length()-1] & rest).bit_count()
        if sites.bit_count() >= 3:
            assert edge_counts[sites] <= 2 * sites.bit_count() - 4
    return graph


def extend(graph, budget, pins):
    remaining = set(range(len(graph)))
    order = []
    while remaining:
        v = next(u for u in sorted(remaining) if len(graph[u] & remaining) + budget[u] <= 3)
        remaining.remove(v)
        order.append(v)
    outgoing = [0] * len(graph)
    for v in reversed(order):
        free_neighbors = sorted(graph[v] - remaining)
        free_count = len(free_neighbors) + 5 - len(graph[v]) - budget[v]
        old_out = outgoing[v] + pins[v]
        chosen = next(k for k in range(free_count + 1) if old_out + k in (1, 4))
        outgoing[v] = old_out + chosen
        for i, u in enumerate(free_neighbors):
            if i >= chosen:
                outgoing[u] += 1
        remaining.add(v)
    assert set(outgoing) <= {1, 4}


def check_spread(graph):
    rng = Random(375)
    sockets = [u for u, row in enumerate(graph) for _ in range(5 - len(row))]
    tests = 0
    for _ in range(40):
        sites = rng.sample(sockets, 7)
        budget = [sites.count(v) for v in range(len(graph))]
        assert max(budget) <= 2
        for signs in product((0, 1), repeat=7):
            pins = [0] * len(graph)
            for v, bit in zip(sites, signs):
                pins[v] += bit
            extend(graph, budget, pins)
            tests += 1
    return tests


if __name__ == '__main__':
    physical = small_physical_words()
    binary, conditional = check_words(physical)
    print(f'{len(physical)} exact words certify {binary} unconditional marking types and {conditional} conditional markings.')
    print(f'{check_spread(sparse_graph())} seven-incidence assignments extend on a graph of minimum degree three.')
