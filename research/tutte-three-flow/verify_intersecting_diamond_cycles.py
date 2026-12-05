"""Check additive shift restrictions, native diamond currents and the quintic closures."""

from collections import deque
from itertools import combinations, product
from random import Random

from verify_diamond_network_smoothing import physical_gate


def shifts(unary, forbidden):
    """Return z_i unequal to unary_i and z_i−z_(i+1) unequal to forbidden_i."""
    for first in range(3):
        if first == unary[0]:
            continue
        previous = {first: (first,)}
        for i in range(1, len(unary)):
            following = {}
            for target in range(3):
                if target == unary[i]:
                    continue
                for source, path in previous.items():
                    if (source-target) % 3 != forbidden[i-1]:
                        following[target] = path + (target,)
                        break
            previous = following
        for last, path in previous.items():
            if (last-first) % 3 != forbidden[-1]:
                return path
    return None


def check_shifts():
    rows = 0
    for m in (3, 4, 6, 8):
        for offsets in product(range(3), repeat=m):
            # Translating each variable makes all unary exclusions zero.
            answer = shifts([0]*m, offsets)
            if m % 2 == 0:
                assert answer is not None
            if offsets == (0,)*m and m % 2:
                assert answer is None
            rows += 1
    for m in (4, 6, 8, 10):
        cycle = [(i, (i+1) % m) for i in range(m)]
        for d in range(2, m-1):
            edges = cycle + [(0,d)]
            target = (2,) + (1,)*(m-1)
            coefficient = 0
            for choices in product((0,1), repeat=len(edges)):
                powers = [0]*m
                for e, choice in zip(edges, choices):
                    powers[e[choice]] += 1
                if tuple(powers) == target:
                    coefficient += (-1)**sum(choices)
            assert coefficient == 2 - (-1)**d
    return rows


def lift(inputs, outputs, gate):
    m = len(inputs)
    prefix = [0]
    for x, y in zip(inputs, outputs):
        prefix.append((prefix[-1]+x-y) % 3)
    assert prefix[-1] == 0
    unary = [(inputs[i]-prefix[i]) % 3 for i in range(m)]
    forbidden = [(-prefix[i+1]) % 3 for i in range(m)]
    choice = shifts(unary, forbidden)
    assert choice is not None
    for i, z in enumerate(choice):
        a = (prefix[i]+z) % 3
        b = (prefix[i+1]+z) % 3
        z_next = choice[(i+1) % m]
        assert (a, inputs[i], b, outputs[i]) in gate
        assert (b, z_next, z, (prefix[i+1]+z_next) % 3) in gate
        assert (z, 0, z, 0) in gate


def graph_checks(m):
    circles = [((i-1) % m, m+i, i, 2*m+i) for i in range(m)]
    ring_arcs = [(c[j-1],c[j]) for c in circles for j in range(4)]
    overlay = [(2*m+i, 2*m+(i+2) % m) for i in range(m)]
    opened = ring_arcs + overlay
    mandatory = []
    for u in range(m, 2*m):
        neighbors = {b if a == u else a for a,b in opened if u in (a,b)}
        assert neighbors == {(u-m-1) % m, u-m}
        mandatory.append(neighbors)
    assert all(len(set.union(*s)) < 2*len(s)
               for s in combinations(mandatory, m//2+1))
    assert all(set(circles[i]).isdisjoint(circles[j])
               for i,j in combinations(range(0,m,2), 2))

    arcs = opened + [(m+i, m+(i+2) % m) for i in range(m)]
    assert len(set(frozenset(e) for e in arcs)) == 6*m
    adj = [set() for _ in range(3*m)]
    for u,v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    assert all(not adj[u] & adj[v] for u,v in arcs)
    # Each incidence arc is one physical vertex. At each diamond all pairs
    # of contacts are joined except the two outgoing (ear) contacts.
    physical = [set() for _ in arcs]
    for u in range(3*m):
        spine = [j for j,e in enumerate(arcs) if e[1] == u]
        ears = [j for j,e in enumerate(arcs) if e[0] == u]
        assert len(spine) == len(ears) == 2
        for a,b in combinations(spine+ears,2):
            if a in ears and b in ears:
                continue
            assert b not in physical[a]
            physical[a].add(b)
            physical[b].add(a)
    assert all(len(s) == 5 for s in physical)
    for sink in range(1,len(physical)):
        # Unit capacities on the native undirected edges.
        capacity = [{v:1 for v in neighbors} for neighbors in physical]
        for _ in range(4):
            parent = {0:None}
            frontier = deque([0])
            while frontier and sink not in parent:
                u = frontier.popleft()
                for v,cap in capacity[u].items():
                    if cap and v not in parent:
                        parent[v] = u
                        frontier.append(v)
            assert sink in parent
            v = sink
            while v:
                u = parent[v]
                capacity[u][v] -= 1
                capacity[v][u] += 1
                v = u


def main():
    rows = check_shifts()
    gate = physical_gate()
    rng = Random(31575)
    words = 0
    for m in (4, 8, 10, 12):
        if m >= 8:
            graph_checks(m)
        samples = (product(range(3), repeat=2*m-1) if m == 4 else
                   (rng.choices(range(3), k=2*m-1) for _ in range(500)))
        for word in samples:
            x, y = list(word[:m]),list(word[m:])
            y.append((sum(x)-sum(y)) % 3)
            lift(x, y, gate)
            words += 1
    print(f'{rows} normalized additive lists; affine coefficient signs checked')
    print(f'{words} balanced physical words; quintic cut checks for m = 8, 10, 12')


if __name__ == '__main__':
    main()
