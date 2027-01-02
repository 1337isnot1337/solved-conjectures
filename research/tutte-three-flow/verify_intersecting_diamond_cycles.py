"""Check additive shift restrictions, native diamond currents and the quintic closures."""

from collections import deque
from itertools import combinations, product
from random import Random

from verify_diamond_network_smoothing import physical_gate


def shifts(unary, forbidden, last_gate=None):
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
            if (last-first) % 3 != forbidden[-1] or (last_gate and last_gate(last, first)):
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
    switch = 1 if m % 2 else 0
    unary = [(inputs[i]-prefix[i]-switch) % 3 for i in range(m)]
    forbidden = [(-prefix[i+1]-switch) % 3 for i in range(m)]

    def last_gate(last, first):
        return ((last+switch) % 3, first, last, (first+switch) % 3) in gate

    choice = shifts(unary, forbidden, last_gate)
    assert choice is not None
    for i, z in enumerate(choice):
        a = (prefix[i]+z+switch) % 3
        b = (prefix[i+1]+z+switch) % 3
        z_next = choice[(i+1) % m]
        assert (a, inputs[i], b, outputs[i]) in gate
        assert (b, z_next, z, (prefix[i+1]+z_next+switch) % 3) in gate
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
               for i,j in combinations(range(0,2*(m//2),2), 2))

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


def tree_certificate(lists, edges):
    # A reverse index order removes one leaf at a time in these rooted trees.
    remaining = list(map(set, lists))
    selected = {}
    for (child, parent), bad in sorted(edges.items(), reverse=True):
        if len(remaining[child]) != 1:
            return None
        color, = remaining[child]
        partners = [y for x, y in bad if x == color and y in remaining[parent]]
        if not partners:
            return None
        partner, = partners
        selected[child, parent] = color, partner
        remaining[parent].remove(partner)
    return selected if not remaining[0] else None


def check_tree_rows(gate, rng):
    tested = failed = sharp = 0
    colors = range(3)
    for n in range(1, 7):
        for parents in product(*(range(i) for i in range(1,n))):
            tree = [(child,parent) for child,parent in enumerate(parents,1)]
            slots = [[] for _ in range(n)]
            for child,parent in tree:
                slots[child].append(parent)
                slots[parent].append(child)
            if max(map(len,slots)) > 3:
                continue
            for planted in (True, False, False):
                lists = []
                for i, occupied in enumerate(slots):
                    allowed = set(colors)
                    for k in range(len(occupied), 3):
                        # Actual singly covered gate, with a baseline 1-k on its ring.
                        if planted:
                            before, other_input, spare_output = (1-k) % 3, 1, 1
                        else:
                            before, other_input, spare_output = rng.choices(colors, k=3)
                        after = (before+other_input-spare_output) % 3
                        allowed &= {z for z in colors if ((before+z) % 3, other_input,
                                                           (after+z) % 3, spare_output) in gate}
                    lists.append(allowed)
                bad_pairs = {}
                for child,parent in tree:
                    if planted:
                        a = (1-slots[child].index(parent)) % 3
                        b = (1-slots[parent].index(child)) % 3
                        c = a
                    else:
                        a,b,c = rng.choices(colors,k=3)
                    d = (a+b-c) % 3
                    bad_pairs[child,parent] = {(x,y) for x in lists[child] for y in lists[parent]
                        if ((a+x) % 3, (b+y) % 3, (c+x) % 3, (d+y) % 3) not in gate}
                has_lift = any(all((row[u],row[v]) not in bad for (u,v),bad in bad_pairs.items())
                               for row in product(*lists))
                certificate = tree_certificate(lists, bad_pairs)
                assert (certificate is None) == has_lift
                if certificate is not None:
                    endpoints = [[] for _ in range(n)]
                    for e, (x,y) in certificate.items():
                        assert (x,y) in bad_pairs[e]
                        endpoints[e[0]].append(x)
                        endpoints[e[1]].append(y)
                    assert all(sorted(values) == sorted(allowed)
                               for values,allowed in zip(endpoints, lists))
                if planted:
                    assert not has_lift
                tested += 1
                failed += not has_lift
                sharp += planted
    print(f'{tested} exact cactus rows, {failed} failure certificates, {sharp} planted tree instances')


def check_extra_current(gate):
    for m in (3, 5, 7):
        for switch in (0, 1, 2):
            def list_ok(z):
                return all(word in gate for word in (
                    ((z+switch) % 3, 1, (z+switch+1) % 3, 0),
                    ((z+switch+1) % 3, 1, (z+switch+1) % 3, 1),
                    ((z+switch+1) % 3, 2, (z+switch) % 3, 0)))
            allowed = [z for z in range(3) if list_ok(z)]
            feasible = any(all(((x+switch) % 3, y, x, (y+switch) % 3) in gate
                               for x,y in zip(row, row[1:]+row[:1]))
                           for row in product(allowed, repeat=m))
            assert feasible == (switch != 0)


def main():
    rows = check_shifts()
    gate = physical_gate()
    rng = Random(31575)
    check_tree_rows(gate, rng)
    check_extra_current(gate)
    words = 0
    for m in (4, 5, 7, 8, 9, 10, 12):
        if m >= 7:
            graph_checks(m)
        samples = (product(range(3), repeat=2*m-1) if m <= 5 else
                   (rng.choices(range(3), k=2*m-1) for _ in range(500)))
        for word in samples:
            x, y = list(word[:m]),list(word[m:])
            y.append((sum(x)-sum(y)) % 3)
            lift(x, y, gate)
            words += 1
    print(f'{rows} normalized additive lists; affine coefficient signs checked')
    print(f'{words} balanced physical words; quintic cut checks for m = 7, 8, 9, 10, 12')


if __name__ == '__main__':
    main()
