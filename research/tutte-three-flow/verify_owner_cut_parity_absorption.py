"""Check componentwise parity absorption and actual ternary leg currents on narrow owner cuts."""

from itertools import product

from verify_cubic_branch_networks import girth
from verify_quartic_parity_responses import edges
from verify_quartic_parity_responses import spanning_tree


def components(graph, sites):
    unseen = set(sites)
    groups = []
    while unseen:
        root = unseen.pop()
        order = [root]
        for u in order:
            new = graph[u] & unseen
            order.extend(sorted(new))
            unseen.difference_update(new)
        groups.append(set(order))
    return groups


def orient(directions, u, v):
    edge = tuple(sorted((u, v)))
    assert directions.get(edge, u) == u
    directions[edge] = u


def outdegree(graph, directions, spokes, u):
    spoke = spokes.get(u, 0)
    return spoke + sum(directions.get(tuple(sorted((u, v)))) == u for v in graph[u])


def complete(graph, directions, spokes, frozen):
    """Keep every direction at frozen owners and every directed defect spoke."""
    directions = dict(directions)
    remaining = set(range(len(graph))) - frozen
    exceptional = []
    for bank in components(graph, remaining):
        ordinary = edges(graph, bank)
        fixed = sum(outdegree(graph, directions, spokes, u) for u in bank)
        # Initially, precisely internal ordinary edges have no direction.
        assert all(e not in directions for e in ordinary)
        if (fixed + len(ordinary) - len(bank)) % 2:
            root = next(r for r in sorted(bank) if graph[r].isdisjoint(frozen)
                        and len(components(graph, bank - {r})) == 1)
            outgoing = spokes.get(root, 0)
            for v in graph[root]:
                if outgoing:
                    orient(directions, root, v)
                else:
                    orient(directions, v, root)
            bank = bank - {root}
            exceptional.append(root)
        order, parent = spanning_tree(graph, bank)
        tree = {tuple(sorted((v, parent[v]))) for v in order[1:]}
        for u, v in edges(graph, bank):
            if (u, v) not in tree:
                orient(directions, u, v)
        for u in reversed(order[1:]):
            v = parent[u]
            if outdegree(graph, directions, spokes, u) % 2:
                orient(directions, v, u)
            else:
                orient(directions, u, v)
    assert len(directions) == sum(map(len, graph)) // 2
    legs = [(4 - 2 * outdegree(graph, directions, spokes, u)) % 3 for u in range(len(graph))]
    assert all(legs)
    return directions, legs, exceptional


def owner_banks():
    shifts = (17, -9, 37, -37, 9, -17)
    base = [{(v - 1) % 90, (v + 1) % 90, (v + shifts[v % 6]) % 90} for v in range(90)]
    assert girth(base) == 10
    graph = [set(row) for row in base] + [{v + 90 for v in row} for row in base]
    graph[0].add(90)
    graph[90].add(0)
    assert girth(graph) == 10
    return graph


def check_component_parities(graph):
    # Both sites at the owner bridge have degree four, and all others have
    # one prescribed defect incidence. Check every legal direction at the pair.
    frozen = {0, 90}
    stars = [e for e in edges(graph, set(range(180))) if frozen.intersection(e)]
    assert len(stars) == 7
    tests = 0
    absorbed = set()
    for parities in product((0, 1), repeat=2):
        spokes = {v: (v // 5) % 2 for v in range(180) if v not in frozen}
        for v, flip in zip((5, 95), parities):
            spokes[v] ^= flip
        for signs in product((0, 1), repeat=7):
            fixed = {e: e[sign] for e, sign in zip(stars, signs)}
            if any(outdegree(graph, fixed, spokes, u) == 2 for u in frozen):
                continue
            full, _, exceptional = complete(graph, fixed, spokes, frozen)
            assert all(full[e] == u for e, u in fixed.items())
            absorbed.add(tuple(v // 90 for v in exceptional))
            tests += 1
    assert absorbed == {(), (0,), (1,), (0, 1)}
    return tests


def check_crossing_reversals(graph):
    selected = [(0, 1), (120, 121)]
    bank = {0, 120}
    frozen = {u for e in selected for u in e}
    spokes = {u: (u // 5) % 2 for u in range(180) if len(graph[u]) == 3}
    fixed = {}
    for u in frozen:
        outgoing = spokes.get(u, 0)
        for v in graph[u]:
            if tuple(sorted((u, v))) in selected:
                continue
            if outgoing:
                orient(fixed, u, v)
            else:
                orient(fixed, v, u)
    for u, v in selected:
        orient(fixed, u, v)
    original, _, _ = complete(graph, fixed, spokes, frozen)
    sums = set()
    for bits in product((0, 1), repeat=2):
        full = dict(original)
        for e, bit in zip(selected, bits):
            full[e] = e[bit]
        legs = [(4 - 2 * outdegree(graph, full, spokes, u)) % 3 for u in range(180)]
        assert all(legs)
        sums.add(sum(legs[u] for u in bank) % 3)
    assert sums == {0, 1, 2}


def check_defect_reversal(graph):
    # Join the 178 spokes to 36 degree-five sites. Two defects joined by an
    # edge take four spokes each. The other 34 each take five. This checks
    # exact currents, independently of the girth used in the general theorem.
    owners = [v for v in range(180) if len(graph[v]) == 3]
    left, right = 5, 95
    others = [v for v in owners if v not in (left, right)]
    first = [left, *others[:3]]
    second = [right, *others[3:6]]
    isolated = [others[i:i + 5] for i in range(6, len(others), 5)]
    assert len(isolated) == 34 and all(len(group) == 5 for group in isolated)
    seen = set()
    translated = []
    for reverse in (0, 1):
        # First defect has its three other incidences inward, the second
        # has them outward. The three-edge route runs coherently either way.
        spokes = {v: 1 for v in first}
        spokes.update({v: 0 for v in second})
        spokes[left], spokes[right] = 1 - reverse, reverse
        for group in isolated:
            spokes.update({v: int(i != 0) for i, v in enumerate(group)})
        for group, internal_out in ((first, 1 - reverse), (second, reverse)):
            assert internal_out + sum(1 - spokes[v] for v in group) in (1, 4)
        sector = set()
        for bridge in (0, 90):
            fixed = {(0, 90): bridge}
            for v in sorted(graph[0] - {90}):
                orient(fixed, v, 0)
            _, legs, _ = complete(graph, fixed, spokes, {0})
            assert sum(legs) % 3 == 0
            sector.add(sum(legs[:90]) % 3)
        assert len(sector) == 2
        translated.append(sector)
        seen.update(sector)
    assert translated[0] != translated[1] and seen == {0, 1, 2}


def check_disconnected_owner_path():
    graph = owner_banks()
    graph[0].remove(90)
    graph[90].remove(0)
    ends = (4, 94)
    extra_pin = 45
    available = [v for v in range(180) if v not in ends]
    groups = [[ends[0], *available[:3]]]
    groups.extend(available[i:i+3] for i in (3, 6, 9, 12))
    groups.append([ends[1], *available[15:18]])
    isolated = [available[i:i+5] for i in range(18, len(available), 5)]
    assert len(isolated) == 32
    # The two selected spokes extend a six-vertex defect path. A pinned
    # terminal uses a further ordinary edge, keeping its leg sign fixed.
    tests = 0
    for pinned in product((False, True), repeat=2):
        for preferences in product((1, 3), repeat=3):
            spokes = {v: i % 2 for i, group in enumerate(groups) for v in group}
            spokes[ends[0]], spokes[ends[1]] = 1, 0
            for group in isolated:
                spokes.update({v: int(i != 0) for i, v in enumerate(group)})
            frozen = {*ends, extra_pin}
            fixed = {}
            extensions = []
            for index, owner in enumerate(ends):
                if not pinned[index]:
                    for v in graph[owner]:
                        orient(fixed, v, owner)
                    continue
                endpoint = min(graph[owner])
                frozen.add(endpoint)
                extensions.append(tuple(sorted((owner, endpoint))))
                if index == 0:
                    orient(fixed, endpoint, owner)
                else:
                    orient(fixed, owner, endpoint)
                for v in graph[owner] - {endpoint}:
                    if preferences[index] == 3:
                        orient(fixed, owner, v)
                    else:
                        orient(fixed, v, owner)
                for v in graph[endpoint] - {owner}:
                    if spokes[endpoint]:
                        orient(fixed, endpoint, v)
                    else:
                        orient(fixed, v, endpoint)
            needed = preferences[2] - spokes[extra_pin]
            for i, v in enumerate(sorted(graph[extra_pin])):
                if i < needed:
                    orient(fixed, extra_pin, v)
                else:
                    orient(fixed, v, extra_pin)
            full, _, _ = complete(graph, fixed, spokes, frozen)
            sums = []
            for reverse in (False, True):
                if reverse:
                    spokes[ends[0]], spokes[ends[1]] = 0, 1
                    for e in extensions:
                        full[e] = next(v for v in e if v != full[e])
                for i, group in enumerate(groups):
                    internal_out = int(i > 0 and reverse) + int(i < 5 and not reverse)
                    assert internal_out + sum(1 - spokes[v] for v in group) in (1, 4)
                legs = [(4 - 2 * outdegree(graph, full, spokes, u)) % 3 for u in range(180)]
                assert all(legs) and sum(legs) % 3 == 0
                pins = {extra_pin: preferences[2]}
                pins.update((u, preferences[i]) for i, u in enumerate(ends) if pinned[i])
                assert all(outdegree(graph, full, spokes, u) == target for u, target in pins.items())
                sums.append(sum(legs[v] for v in range(90) if v not in pins) % 3)
            assert sums[0] != sums[1]
            tests += 1
    return tests


if __name__ == '__main__':
    owners = owner_banks()
    print(f'{check_component_parities(owners)} frozen owner assignments extend, covering both independent parity corrections.')
    check_crossing_reversals(owners)
    check_defect_reversal(owners)
    print('Two independent ordinary reversals and a defect route across a single owner bridge give all three physical sums.')
    print(f'{check_disconnected_owner_path()} disconnected-component path and pin choices have two marked sums.')
