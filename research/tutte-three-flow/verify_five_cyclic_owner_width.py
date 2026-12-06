"""Check physical pin transfers, the hypergraph tree criterion and protected edges."""

from collections import Counter
from itertools import combinations, permutations, product

from verify_cubic_branch_networks import girth
from verify_quartic_parity_responses import edges


def check_pin_transfers():
    checked = 0
    for count in (1, 2):
        for degrees in product((3, 4), repeat=count):
            sizes = [degree - (count - 1) for degree in degrees]
            width = sum(sizes)
            for targets in product((1, 3), repeat=count):
                for exception in [None, *(i for i, d in enumerate(degrees) if d == 3)]:
                    states = set()
                    for word in product((0, 1), repeat=width):
                        # Each bit is one outgoing incidence at the pinned owner.
                        for internal in (((),) if count == 1 else ((0, 1), (1, 0))):
                            start = 0
                            for i, size in enumerate(sizes):
                                outgoing = sum(word[start:start + size])
                                start += size
                                if count == 2:
                                    outgoing += internal[i]
                                if degrees[i] == 3:
                                    outgoing += (targets[i] == 3) != (exception == i)
                                if outgoing != targets[i]:
                                    break
                            else:
                                states.add(sum(bit << j for j, bit in enumerate(word)))
                    assert states
                    if exception is None:
                        differences = {a ^ b for a in states for b in states}
                        for i, j in combinations(range(width), 2):
                            assert (1 << i) | (1 << j) in differences
                            checked += 1
    return checked


def partitions(count):
    blocks = [()]
    for v in range(count):
        following = []
        for partition in blocks:
            following.append((*partition, 1 << v))
            for i, block in enumerate(partition):
                following.append((*partition[:i], block | (1 << v), *partition[i+1:]))
        blocks = following
    return blocks


def check_hypergraph_trees():
    tested = 0
    for n in (2, 3, 4):
        hyperedges = [h for h in range(1 << n) if h.bit_count() >= 2]
        # A direct spanning-tree witness chooses n-1 distinct hyperedges and
        # an ordinary pair from each. Precompute the possible witness masks.
        ordinary = [h for h in hyperedges if h.bit_count() == 2]
        trees = []
        for choice in combinations(ordinary, n - 1):
            reached = 1
            for _ in range(n - 1):
                for pair in choice:
                    if pair & reached:
                        reached |= pair
            if reached == (1 << n) - 1:
                trees.append(choice)
        witnesses = set()
        for selected in combinations(range(len(hyperedges)), n - 1):
            if any(all(hyperedges[i] & pair == pair for i, pair in zip(order, tree))
                   for order in permutations(selected) for tree in trees):
                witnesses.add(sum(1 << i for i in selected))
        requirements = []
        for blocks in partitions(n):
            mask = sum(1 << i for i, h in enumerate(hyperedges)
                       if sum(bool(h & b) for b in blocks) >= 2)
            requirements.append((mask, len(blocks) - 1))
        for family in range(1 << len(hyperedges)):
            criterion = all((family & mask).bit_count() >= minimum for mask, minimum in requirements)
            assert criterion == any(family & witness == witness for witness in witnesses)
            tested += 1
    return tested


def characters(vertex_count, bank):
    adjacency = [[] for _ in range(vertex_count)]
    for i, (u, v) in enumerate(bank):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    order = [0]
    parent = {0: None}
    for u in order:
        for v, i in adjacency[u]:
            if v not in parent:
                order.append(v)
                parent[v] = (u, i)
    if len(order) < vertex_count:
        return None
    tree = {step[1] for step in parent.values() if step is not None}
    frequency = [0] * len(bank)
    difference = [0] * vertex_count
    for bit, i in enumerate(index for index in range(len(bank)) if index not in tree):
        u, v = bank[i]
        frequency[i] = 1 << bit
        difference[u] ^= frequency[i]
        difference[v] ^= frequency[i]
    for v in reversed(order[1:]):
        u, i = parent[v]
        frequency[i] = difference[v]
        difference[u] ^= difference[v]
    assert difference[0] == 0
    counts = Counter(frequency)
    return [value != 0 and counts[value] == 1 for value in frequency]


def check_disconnected_pin_group():
    # Two banks from the 90-vertex cubic graph used in the defect parity test.
    shifts = (17, -9, 37, -37, 9, -17)
    graph = [{(v - 1) % 90, (v + 1) % 90, (v + shifts[v % 6]) % 90} for v in range(90)]
    assert girth(graph) == 10
    base = edges(graph, set(range(90)))
    left = [(0, 1), (60, 61), (30, 31)]
    right = [(0, 1), (60, 61), (31,)]
    pins = [(*p, *(v + 90 for v in q)) for p, q in zip(left, right)]
    bank = [e for e in base if e not in left]
    bank.extend((u + 90, v + 90) for u, v in base if (u, v) not in right)
    native_and_anchor = [set() for _ in range(184)]
    for u, v in [*bank, *((180 + i, v) for i, pin in enumerate(pins) for v in pin),
                  *((180 + i, 183) for i in range(3))]:
        native_and_anchor[u].add(v)
        native_and_anchor[v].add(u)
    assert girth(native_and_anchor) >= 9
    assert characters(180, bank) is None
    internal = set()
    crossing = set()
    for wires in product(*(combinations(pin, 2) for pin in pins)):
        independent = characters(180, [*bank, *wires])
        if independent is None:
            continue
        cross = {i for i, (u, v) in enumerate(wires) if u < 90 <= v}
        for i, (u, v) in enumerate(bank):
            if independent[i] and any(u not in pins[j] and v not in pins[j] for j in cross):
                internal.add((u, v))
        for j in cross:
            if independent[len(bank) + j]:
                crossing.add((j, *wires[j]))
    assert internal == set(bank)
    expected = {(i, u, v) for i, pin in enumerate(pins) for u, v in combinations(pin, 2) if u < 90 <= v}
    assert crossing == expected
    return len(internal), len(crossing)


if __name__ == '__main__':
    print(f'{check_pin_transfers()} prescribed pairs of ordinary incidences can switch.')
    print(f'{check_hypergraph_trees()} labeled hypergraphs agree with the spanning-tree test.')
    internal, crossing = check_disconnected_pin_group()
    print(f'All {internal} internal and {crossing} crossing choices admit a protected character after wiring.')
