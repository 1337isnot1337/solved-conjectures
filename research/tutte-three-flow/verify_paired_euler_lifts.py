"""Check parity factors, ternary lifts and the signed component criterion."""

from collections import Counter
from itertools import combinations, product


def orient_layer(edges, matching):
    """Orient closed trails in the quotient and return native divergences."""
    bank = {v: i for i, pair in enumerate(matching) for v in pair}
    incidence = [[] for _ in matching]
    for i, (u, v) in enumerate(edges):
        incidence[bank[u]].append((i, bank[v], 1))
        incidence[bank[v]].append((i, bank[u], -1))
    assert all(len(star) % 2 == 0 for star in incidence)
    divergence = Counter()
    component = {}
    used = set()
    for start in range(len(matching)):
        stack = [start]
        while stack:
            here = stack[-1]
            if not incidence[here]:
                stack.pop()
                continue
            i, there, sign = incidence[here].pop()
            if i in used:
                continue
            used.add(i)
            component[here] = component[there] = start
            u, v = edges[i]
            divergence[u] += sign
            divergence[v] -= sign
            stack.append(there)
    assert len(used) == len(edges)
    assert all(divergence[u] == -divergence[v] for u, v in matching)
    return divergence, component


def signed_consistency(constraints):
    adjacency = {}
    for red, blue, label in constraints:
        adjacency.setdefault(red, []).append((blue, label))
        adjacency.setdefault(blue, []).append((red, label))
    sign = {}
    for root in adjacency:
        if root in sign:
            continue
        sign[root] = 1
        stack = [root]
        while stack:
            node = stack.pop()
            for other, label in adjacency[node]:
                wanted = label * sign[node]
                if other in sign and sign[other] != wanted:
                    return False
                if other not in sign:
                    sign[other] = wanted
                    stack.append(other)
    return True


def check_factor(ordinary, matching, selected, active):
    red, red_component = orient_layer([ordinary[i] for i in selected], matching)
    blue, blue_component = orient_layer(
        [edge for i, edge in enumerate(ordinary) if i not in selected], matching
    )
    constraints = []
    for j, (u, v) in enumerate(matching):
        totals = [red[u] + blue[u], -red[u] + blue[u]]
        if j in active:
            assert sum(abs(value) == 2 for value in totals) == 1
            assert abs(red[u]) in (1, 3) and abs(blue[u]) in (1, 3)
            if abs(red[u]) == abs(blue[u]) == 1:
                constraints.append(
                    ((0, red_component[j]), (1, blue_component[j]), red[u] * blue[u])
                )
            else:
                assert all(value % 3 for value in totals)
        for flip, total in zip((1, -1), totals):
            current = -total % 3
            assert (total + current) % 3 == 0
            assert (flip * red[v] + blue[v] - current) % 3 == 0
    # Compare actual native lifts over every component reversal to the cycle test.
    names = sorted({(0, x) for x in red_component.values()} |
                   {(1, x) for x in blue_component.values()})
    for signs in product((-1, 1), repeat=len(names)):
        orientation = dict(zip(names, signs))
        if all(
            (orientation[0, red_component[j]] * red[matching[j][0]] +
             orientation[1, blue_component[j]] * blue[matching[j][0]]) % 3
            for j in active
        ):
            works = True
            break
    else:
        works = False
    assert works == signed_consistency(constraints)
    return works


def check_even_component():
    matching = [(0, 1), (2, 3), (4, 5)]
    ordinary = [e for e in combinations(range(6), 2) if e not in matching]
    factor_count = works_count = 0
    for mask in range(1 << len(ordinary)):
        selected = [i for i in range(len(ordinary)) if mask >> i & 1]
        degree = Counter(v for i in selected for v in ordinary[i])
        if all(degree[v] % 2 for v in range(6)):
            factor_count += 1
            works_count += check_factor(ordinary, matching, selected, range(3))
    assert factor_count == 128
    return factor_count, works_count


def check_odd_components():
    matching = [(i, 7 + i) for i in range(7)]
    ordinary = [(base + i, base + (i + step) % 7)
                for base in (0, 7) for step in (1, 2) for i in range(7)]
    # Exhaust native cuts up to reversal. The selected matching is tight on all five-cuts.
    for mask in range(1, 1 << 13):
        def crosses(edge):
            u, v = edge
            return ((mask >> u) ^ (mask >> v)) & 1

        matched = sum(map(crosses, matching))
        width = matched + sum(map(crosses, ordinary))
        assert width >= 5 and (width != 5 or matched == 1)
    # Here J is exactly two odd sites with seven parallel links.
    active_counts = Counter()
    for omission in range(7):
        active = set(range(7)) - {omission}
        active_counts.update(active)
        selected = set()
        for base in (0, 7):
            sites = sorted(base + i for i in active)
            for a, b in zip(sites[::2], sites[1::2]):
                selected.update(ordinary.index((v, v + 1)) for v in range(a, b))
        check_factor(ordinary, matching, selected, active)
    assert set(active_counts.values()) == {6}
    return len(active_counts)



def check_alternating_coherence():
    matching = [(0, 1), (2, 3), (4, 5)]
    ordinary = [edge for edge in combinations(range(6), 2) if edge not in matching]
    tests = 0
    for second in combinations(combinations(range(6), 2), 3):
        if len({v for pair in second for v in pair}) != 6:
            continue
        residual = [edge for edge in ordinary if edge not in second]
        for j, (u, v) in enumerate(matching):
            if (u, v) in second:
                continue
            # Keep the two ends of this edge separate, contracting every other match.
            site = {x: i for i, pair in enumerate(matching) for x in pair}
            site[v] = len(matching)
            edges = [(site[a], site[b]) for a, b in residual]
            min_cut = min(sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in edges)
                          for mask in range(1 << len(matching)) if mask >> j & 1)
            coherent = False
            for orientations in product((-1, 1), repeat=len(edges)):
                div = Counter()
                for sign, (a, b) in zip(orientations, edges):
                    div[a] += sign
                    div[b] -= sign
                if abs(div[j]) == 3 and all(div[i] == 0 for i in range(3) if i != j):
                    coherent = True
                    break
            assert coherent == (min_cut >= 3)
            tests += 1
    return tests


if __name__ == "__main__":
    factors, feasible = check_even_component()
    joins = check_odd_components()
    print(f"K6: {factors} parity factors, {feasible} pass the signed-cycle test")
    print(f"Two odd components: {joins} single-link joins, each edge active six times")
    print(f"K6: {check_alternating_coherence()} native cut and coherent-orientation tests")
