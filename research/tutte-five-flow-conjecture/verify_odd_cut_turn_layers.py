"""Compare compatible turns and the joint three-circuit sign test to physical currents."""

from itertools import combinations, product


def edge(u, v):
    return (min(u, v), max(u, v))


def circuits(edges):
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    assert all(len(adjacent) == 2 for adjacent in neighbors.values())
    unseen = set(neighbors)
    result = []
    while unseen:
        start = min(unseen)
        vertex, previous = start, None
        cycle = {}
        while vertex in unseen:
            unseen.remove(vertex)
            other = next(u for u in neighbors[vertex] if u != previous)
            cycle[edge(vertex, other)] = 1 if vertex < other else -1
            previous, vertex = vertex, other
        assert vertex == start
        result.append(cycle)
    return result


def oriented(family):
    for signs in product((-1, 1), repeat=len(family)):
        yield {e: sign * value for sign, circle in zip(signs, family)
               for e, value in circle.items()}


def signed_intervals(circle, marks, phase):
    """Choose alternate closed arcs between consecutive marked sites."""
    ends = [i for i, site in enumerate(circle) if site in marks]
    assert len(ends) % 2 == 0
    arcs = set()
    for k in range(phase, len(ends), 2):
        i = ends[k]
        after = ends[(k + 1) % len(ends)]
        while i != after:
            j = (i + 1) % len(circle)
            arcs.add(edge(circle[i], circle[j]))
            i = j
    return arcs


def contact_certificate(factor, long, repair, shared_matching):
    """Retain one physical witness for each distinct resolved prohibition."""
    def labels(family, offset=0):
        return {e: (i + offset, sign) for i, circle in enumerate(family)
                for e, sign in circle.items()}

    f_labels = labels(factor)
    r_labels = labels(repair, len(factor))
    l_labels = labels(long)
    blockers = [{1: [], -1: []} for _ in long]
    residual_types = set()
    for e in l_labels.keys() & r_labels.keys():
        li, lv = l_labels[e]
        ri, rv = r_labels[e]
        for ls in (-1, 1):
            if e in shared_matching:
                demand = ((ri, -ls * lv * rv),)
            else:
                fi, fv = f_labels[e]
                demand = ((fi, -ls * lv * fv), (ri, ls * lv * rv))
            blockers[li][ls].append((demand, e))
            residual_types.add(demand)

    intervals = sum(e not in f_labels for circle in repair for e in circle)
    bound = 2 * (intervals + len(shared_matching))
    assert len(residual_types) <= bound
    witnesses = {}
    for sides in blockers:
        for (a, ea), (b, eb) in product(sides[-1], sides[1]):
            witnesses.setdefault(tuple(sorted((a, b))), (ea, eb))
    contacts = {e for pair in witnesses.values() for e in pair}
    assert len(contacts) <= bound * (bound + 1)
    return contacts


def pairings(sites):
    if not sites:
        yield ()
        return
    first, *remaining = sites
    for i, other in enumerate(remaining):
        for tail in pairings(remaining[:i] + remaining[i + 1:]):
            yield ((first, other),) + tail


def local_circles(outside, inside):
    joins = {}
    for pairing in (outside, inside):
        for a, b in pairing:
            joins.setdefault(a, []).append(b)
            joins.setdefault(b, []).append(a)
    seen = set()
    count = 0
    for start in joins:
        if start in seen:
            continue
        count += 1
        stack = [start]
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(joins[v])
    return count


def check_pairing_bound():
    count = 0
    for m in range(1, 7):
        n = 2 * m
        first = [(i, i + 1) for i in range(0, n, 2)]
        second = [(i, (i + 1) % n) for i in range(1, n, 2)]
        for outside in pairings(list(range(n))):
            k = local_circles(outside, first)
            other = local_circles(outside, second)
            assert k + other <= m + 1
            assert min(k, other) - 1 <= (m - 1) // 2
            count += 1
    return count


def check_petersen():
    rims = [[0, 1, 2, 3, 4], [5, 7, 9, 6, 8]]
    spokes = [(i, i + 5) for i in range(5)]
    rim_edges = {edge(c[i - 1], c[i]) for c in rims for i in range(len(c))}
    graph = rim_edges | set(spokes)
    matching_count = orientation_count = passing = 0
    for chosen in combinations(sorted(graph), 5):
        if len({v for e in chosen for v in e}) != 10:
            continue
        matching_count += 1
        remaining = sorted(graph - set(chosen))
        factor = circuits(remaining)
        turns = set()
        for bits in product((0, 1), repeat=10):
            div = [0] * 10
            for e, value in zip(remaining, bits):
                sign = next(c[e] for c in factor if e in c)
                u, v = e
                div[u] += sign * value
                div[v] -= sign * value
            if all(div[u] + div[v] == 0 for u, v in chosen):
                turns.add(sum(1 << i for i, (u, _) in enumerate(chosen) if div[u]))
        assert len(turns) == 11
        assert max(s.bit_count() for s in turns) == 2
        covered = {x | y for x in turns for y in turns if x & y == 0}
        assert covered == {s for s in range(32) if s.bit_count() % 2 == 0}

    factor = circuits(rim_edges)
    for o, y in ((o, y) for o in spokes for y in spokes if o != y):
        for phases in product((0, 1), repeat=4):
            leftover = set(spokes) - {o}
            forest_ends = {v for e in leftover for v in e}
            routed_ends = set(o + y)
            l_edges = set(leftover)
            r_edges = {o, y}
            for i, circle in enumerate(rims):
                l_edges |= signed_intervals(circle, forest_ends, phases[i])
                r_edges |= signed_intervals(circle, routed_ends, phases[2 + i])
            long = circuits(l_edges)
            repair = circuits(r_edges)
            assert len(repair) == 1
            certificate = contact_certificate(factor, long, repair, {y})
            for f, r in product(oriented(factor), oriented(repair)):
                # Eliminating each L sign independently is equivalent to having
                # no pair of contacts that rule out its opposite orientations.
                def admissible(l, contacts=graph):
                    return (y not in contacts or y not in l or l[y] == r[y]) and all(
                        l[e] == f[e] or r[e] == f[e]
                        for e in contacts & l.keys() & r.keys() & f.keys()
                    )
                projected = all(any(admissible(l) for l in oriented([circle]))
                                for circle in long)
                assert projected == all(any(admissible(l, certificate)
                                            for l in oriented([circle])) for circle in long)
                has_row = False
                for l in oriented(long):
                    orientation_count += 1
                    values = {e: 2 * f.get(e, 0) + l.get(e, 0) + r.get(e, 0) for e in graph}
                    assert all(abs(value) <= 4 for value in values.values())
                    assert all(value != 0 for value in values.values()) == admissible(l)
                    if admissible(l):
                        has_row = True
                        passing += 1
                assert has_row == projected
    assert matching_count == 6 and 0 < passing < orientation_count
    print(f"{matching_count} matchings, {orientation_count} three-family orientations, "
          f"{passing} full integer five-flows counted with their constructions")


if __name__ == "__main__":
    check_petersen()
    print(f"{check_pairing_bound()} local routing pairs through degree twelve")
