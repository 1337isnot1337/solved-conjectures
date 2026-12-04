"""Compare the two switch transfers with enumeration on the original cubic graph."""

from collections import defaultdict
from itertools import combinations, product


def physical_graph(sinks, word):
    """Give each physical switch two vertices, with its hole directed left to right."""
    branches = len(sinks) // 3
    heads = [wire // 3 for wire in range(len(sinks))]
    edges = []
    for index, (i, j) in enumerate(word):
        left = 2 * branches + 2 * index
        edges.extend(((heads[i], left, False), (heads[j], left + 1, False)))
        edges.append((left, left + 1, True))
        heads[i], heads[j] = left, left + 1
    edges.extend((head, branches + sink, False) for head, sink in zip(heads, sinks))
    return edges


def enumerate_physical(edges, modulus):
    """Choose chord currents freely and determine all tree currents from conservation."""
    vertices = 1 + max(max(u, v) for u, v, _ in edges)
    adjacency = [[] for _ in range(vertices)]
    for i, (u, v, _) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    order = [0]
    parent = {0: None}
    for u in order:
        for v, index in adjacency[u]:
            if v not in parent:
                order.append(v)
                parent[v] = (u, index)
    assert len(order) == vertices
    tree = {entry[1] for entry in parent.values() if entry is not None}
    chords = [i for i in range(len(edges)) if i not in tree]
    domains = [range(0 if modulus == 3 and edges[i][2] else 1, modulus) for i in chords]
    total = filled = 0
    for values in product(*domains):
        balance = [0] * vertices
        fills = False
        for i, value in zip(chords, values):
            u, v, hole = edges[i]
            balance[u] -= value
            balance[v] += value
            fills |= hole and value != 0
        for child in reversed(order[1:]):
            up, index = parent[child]
            residue = balance[child] % modulus
            hole = edges[index][2]
            if residue == 0 and (modulus == 5 or not hole):
                break
            fills |= hole and residue != 0
            balance[up] += balance[child]
        else:
            assert balance[0] % modulus == 0
            total += 1
            filled += int(fills)
    return total, filled


def initial_states(n):
    triples = [row for row in product(range(1, 5), repeat=3) if sum(row) % 5 == 0]
    return {sum(groups, ()): 1 for groups in product(triples, repeat=n // 3)}


def transfer(states, i, j):
    result = defaultdict(int)
    for state, weight in states.items():
        for current in range(1, 5):
            a, b = (state[i] + current) % 5, (state[j] - current) % 5
            if a and b:
                target = list(state)
                target[i], target[j] = a, b
                result[tuple(target)] += weight
    return result


def five_count(sinks, word):
    initial = initial_states(len(sinks))
    states = initial
    kept = []
    for i, j in word:
        after = transfer(states, i, j)
        assert len(after) >= len(states)
        if len(after) == len(states):
            assert after.keys() == states.keys()
        else:
            assert (len(after) - len(states)) % 4 == 0
            kept.append((i, j))
        states = after
    compressed = initial
    for i, j in kept:
        compressed = transfer(compressed, i, j)
    assert compressed.keys() == states.keys()
    total = 0
    for state, weight in states.items():
        if all(sum(x for x, dest in zip(state, sinks) if dest == v) % 5 == 0
               for v in set(sinks)):
            total += weight
    return total, len(kept)


def improvement_by_routing(sinks, word):
    n = len(sinks)
    r = n // 3
    for size in range(1, r):
        for chosen in combinations(range(r), size):
            states = {tuple(int(wire // 3 in chosen) for wire in range(n))}
            for i, j in word:
                routed = set(states)
                for state in states:
                    swapped = list(state)
                    swapped[i], swapped[j] = state[j], state[i]
                    routed.add(tuple(swapped))
                states = routed
            for state in states:
                if all(len({x for x, dest in zip(state, sinks) if dest == v}) == 1
                       for v in range(r)):
                    return True
    return False


def check_fibers():
    for residue in range(5):
        fiber = {a for a in range(1, 5) if (residue - a) % 5}
        for size in range(len(fiber) + 1):
            for choice in combinations(fiber, size):
                states = set(choice)
                after = {a for a in fiber if any(a != b for b in states)}
                assert len(after) >= len(states)
                assert (len(after) == len(states)) == (after == states)


def main():
    check_fibers()
    models = (
        ((0, 0, 0), [(0, 1), (1, 2), (0, 2)]),
        ((0, 0, 1, 0, 1, 1), [(0, 1), (2, 3), (1, 5), (0, 4)]),
    )
    cases = shortened = improved = 0
    for sinks, alphabet in models:
        for length in range(4):
            for word in product(alphabet, repeat=length):
                edges = physical_graph(sinks, word)
                direct, _ = enumerate_physical(edges, 5)
                counted, retained = five_count(sinks, word)
                assert counted == direct
                _, augmentations = enumerate_physical(edges, 3)
                assert bool(augmentations) == improvement_by_routing(sinks, word)
                shortened += int(retained < length)
                improved += int(augmentations > 0)
                cases += 1
    assert 0 < shortened < cases and 0 < improved < cases
    print(f"{cases} physical graphs: both transfers verified; "
          f"{shortened} shortened words; {improved} strict ternary improvements")


if __name__ == "__main__":
    main()
