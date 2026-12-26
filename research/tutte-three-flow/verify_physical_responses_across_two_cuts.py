"""Check physical pinning across a quotient with a dense three-edge-connected class."""

from collections import deque
from fractions import Fraction

from verify_maximum_average_four_responses import check_signs, example, moore, stars
from verify_two_forest_terminal_responses import join, local_edge_connectivity


def diamond_chain(diamonds):
    quotient = [set() for _ in range(3*diamonds + 1)]
    for i in range(diamonds):
        join(quotient, i, i+1)
        for t in (diamonds+1+2*i, diamonds+2+2*i):
            join(quotient, i, t)
            join(quotient, i+1, t)
    return quotient


def check_quotient(quotient):
    checked = 0
    for mask in range(1, 1 << len(quotient)):
        if mask.bit_count() < 2:
            continue
        subset = {u for u in range(len(quotient)) if mask >> u & 1}
        root = min(subset)
        reached, order = {root}, [root]
        for u in order:
            for v in (quotient[u] & subset) - reached:
                reached.add(v)
                order.append(v)
        if reached == subset:
            assert sum(len(quotient[u] & subset) for u in subset) <= 4*len(subset) - 4
            checked += 1
    return checked


def linked_copies(base, quotient):
    n = len(base)
    graph = [{n*i + v for v in row} for i in range(len(quotient)) for row in base]
    ports = [[n*i + u for u, row in enumerate(base) if len(row) == 3] for i in range(len(quotient))]
    for i, row in enumerate(quotient):
        for j in sorted(row):
            if i < j:
                join(graph, ports[i].pop(), ports[j].pop())
    return graph


def check_girth_at_new_edges(graph, size, ordinary_sites):
    # A short cycle not contained in one augmented bag uses an interbag edge.
    for u, row in enumerate(graph[:ordinary_sites]):
        for v in row:
            if v >= ordinary_sites or u // size >= v // size:
                continue
            seen, queue = {u}, deque([(u, 0)])
            while queue:
                x, distance = queue.popleft()
                if distance == 7:
                    continue
                for y in graph[x] - seen:
                    if x == u and y == v:
                        continue
                    assert y != v
                    seen.add(y)
                    queue.append((y, distance + 1))


def check_physical_quotient(base, quotient, hub_count, expected_surplus):
    subsets = check_quotient(quotient)
    native = linked_copies(base, quotient)
    hubs = hub_count*len(base)
    induced = sum(v < hubs for row in native[:hubs] for v in row) // 2
    assert induced == 2*hubs + expected_surplus
    assert sum(map(len, native)) // 2 == 2*len(native) + sum(map(len, quotient)) // 2
    # Two different hub pieces can now receive one star each. Their local
    # diameter-two stars preserve ambient girth: all new interbag connections
    # are at different physical ports than these pins and in different copies.
    left = stars(base, False)[:3]
    right = stars(base, False)[:3]
    owners = left + [3*len(base) + u for u in right]
    assert all(len(native[u]) == 3 for u in owners)
    augmented = [set(row) for row in native] + [set(), set()]
    for anchor, group in enumerate((owners[:3], owners[3:]), len(native)):
        for owner in group:
            join(augmented, anchor, owner)
    check_girth_at_new_edges(augmented, len(base), len(native))
    assignments = check_signs(native, owners)
    print(f'{subsets} connected nonsingleton quotient subsets satisfy the two-forest bound.')
    print(f'{len(native)} sites and {sum(map(len,native))//2} edges; a {hubs}-site 3-edge-connected class has surplus {expected_surplus}.')
    print(f'All {assignments} prescribed two-star words extend on the physical graph.')


if __name__ == '__main__':
    assert moore(Fraction(16, 5)) > 60
    for lo, next_lo in [(3, 73), (73, 157), (157, 159)]:
        assert moore(4 - Fraction(2, lo)) > next_lo-1
    assert Fraction(28*159, 155) < 29
    base = example()
    # The group is transitive on high sites and every edge has a high end.
    # Translating a cut edge to a neighbor of 0 certifies edge connectivity.
    connectivities = [local_edge_connectivity(base, v) for v in sorted(base[0])]
    assert min(connectivities) >= 3
    print('Adjacent edge connectivities in the native bag:', connectivities)
    check_physical_quotient(base, diamond_chain(3), 4, 3)
    cube = [{v ^ bit for bit in (1, 2, 4)} for v in range(8)]
    assert all(local_edge_connectivity(cube, v) == 3 for v in cube[0])
    check_physical_quotient(base, cube, 8, 12)
