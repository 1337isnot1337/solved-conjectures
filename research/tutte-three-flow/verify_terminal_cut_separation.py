"""Replay the terminal cut average and the four-edge separation certificate."""

from itertools import combinations
from math import comb


def check_network(order, terminals, edges):
    terminal_mask = (1 << terminals) - 1
    minimum = {a: (len(edges) + 1, 0) for a in range(1, terminal_mask)}
    for shore in range(1, (1 << order) - 1):
        trace = shore & terminal_mask
        if trace not in minimum:
            continue
        boundary = sum(1 << i for i, (u, v) in enumerate(edges)
                       if ((shore >> u) ^ (shore >> v)) & 1)
        minimum[trace] = min(minimum[trace], (boundary.bit_count(), boundary))
    isolation_sum = sum(minimum[1 << i][0] for i in range(terminals))
    for size in range(1, terminals):
        total = sum(cost for a, (cost, _) in minimum.items() if a.bit_count() == size)
        assert terminals * (terminals - 1) * total >= (
            comb(terminals, size) * size * (terminals - size) * isolation_sum)

    def component_masks(deleted):
        adjacency = [[] for _ in range(order)]
        for i, (u, v) in enumerate(edges):
            if not deleted & (1 << i):
                adjacency[u].append(v)
                adjacency[v].append(u)
        unseen = set(range(order))
        while unseen:
            start = unseen.pop()
            stack = [start]
            marked = set()
            while stack:
                u = stack.pop()
                if u < terminals:
                    marked.add(u)
                for v in adjacency[u]:
                    if v in unseen:
                        unseen.remove(v)
                        stack.append(v)
            yield marked

    if max(cost for cost, _ in minimum.values()) > 2:
        return False
    assert isolation_sum <= 6
    separator = 0
    for component in component_masks(0):
        if len(component) < 2:
            continue
        skip = max(component, key=lambda i: minimum[1 << i][0])
        for terminal in component - {skip}:
            separator |= minimum[1 << terminal][1]
    assert separator.bit_count() <= 4
    assert all(len(block) <= 1 for block in component_masks(separator))
    return True


if __name__ == '__main__':
    cases = small_cut = 0
    for order in range(2, 6):
        pairs = list(combinations(range(order), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            for terminal_count in range(2, order + 1):
                small_cut += check_network(order, terminal_count, edges)
                cases += 1
    star = [(leaf, 5) for leaf in range(5)]
    assert check_network(6, 5, star)
    print(f'{cases} terminal networks satisfy the cut average; '
          f'{small_cut} have binary cut maximum at most two and a verified separator')
