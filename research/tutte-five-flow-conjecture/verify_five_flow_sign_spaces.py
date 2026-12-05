"""Compare five-flow phases and token ranks with exact cuts and slot matchings."""

from itertools import combinations, product

from verify_magnitude_cut_matchings import graph_data


def positive_sets(edges, data):
    adjacency, parent, order, chords, _ = data
    found = set()
    count = 0
    for values in product(range(1, 5), repeat=len(chords)):
        current = [0] * len(edges)
        net = [0] * len(order)
        for edge, value in zip(chords, values):
            u, v = edges[edge]
            current[edge] = value
            net[u] += value
            net[v] -= value
        for v in reversed(order[1:]):
            u, edge = parent[v]
            current[edge] = (net[v] if edges[edge][1] == v else -net[v]) % 5
            if current[edge] == 0:
                break
            net[u] += net[v]
        else:
            phase = 0
            for v, star in enumerate(adjacency):
                residues = [((1 if edges[e][0] == v else -1) * current[e]) % 5
                            for _, e in star]
                total = sum((0, 1, -3, 3, -1)[a] for a in residues)
                assert abs(total) == 5
                if total == 5:
                    phase |= 1 << v
            found.add(phase)
            count += 1
    return found, count


def matchable(slots, incidences, removed=()):
    owners = {}
    removed = set(removed)

    def augment(v, seen):
        for token in incidences[v]:
            if token in removed or token in seen:
                continue
            seen.add(token)
            if token not in owners or augment(owners[token], seen):
                owners[token] = v
                return True
        return False

    return all(augment(v, set()) for v in slots)


def check_edge_circuit(w, edges, slots, p):
    # Transpose the incidence problem: assign each token to a compulsory slot.
    choices = [[j for j, owner in enumerate(slots) if owner in edge]
               for edge in edges for _ in range(3)]
    eligible = [token for token in range(3 * len(edges)) if w not in edges[token // 3]]
    assert not matchable(eligible, choices)
    support = {token for token in eligible
               if matchable([t for t in eligible if t != token], choices)}
    selected = {t // 3 for t in support}
    assert len(support) == 3 * len(selected) and selected
    vertices = {v for e in selected for v in edges[e]}
    assert selected == {e for e, (u, v) in enumerate(edges) if u in vertices and v in vertices}
    assert len(support) == 2 * len(vertices) + 5 * sum(p >> v & 1 for v in vertices) + 1
    assert not matchable(support, choices)
    assert all(matchable(support - {t}, choices) for t in support)


def components(mask, adjacency):
    unseen = {i for i in range(len(adjacency)) if mask >> i & 1}
    while unseen:
        reached = [unseen.pop()]
        for v in reached:
            for w, _ in adjacency[v]:
                if w in unseen:
                    unseen.remove(w)
                    reached.append(w)
        yield set(reached)


def check(name, edges):
    data = graph_data(edges)
    n = len(data[0])
    phases, count = positive_sets(edges, data)
    incident = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        for end in (u, v):
            incident[end].extend(range(3 * e, 3 * e + 3))
    shores = range(1 << n)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    original = [7 * s.bit_count() - 3 * sum(s & e == e for e in edge_masks)
                for s in shores]
    phase_count = rank_cases = endpoint_cases = circuits = 0
    for p in shores:
        size = p.bit_count()
        if size not in (n // 2, n // 2 - 1):
            continue
        slack = [original[s] - 5 * (s & p).bit_count() for s in shores]
        slots = [v for v in range(n) for _ in range(7 if p & (1 << v) else 2)]
        eligible = matchable(slots, incident)
        assert eligible == (min(slack) >= 0)
        if size == n // 2:
            assert eligible == (p in phases)
            phase_count += eligible
            continue
        if not eligible:
            continue
        ranks = []
        for v in range(n):
            d = min(slack[s] for s in shores if s & (1 << v))
            expected = min(5, d)
            assert matchable(slots + [v] * expected, incident)
            assert not matchable(slots + [v] * (expected + 1), incident)
            ranks.append(expected)
            if expected == 4:
                check_edge_circuit(v, edges, slots, p)
                circuits += 1
        if name == "cube" and p == 7:
            assert ranks == [0, 0, 0, 1, 4, 4, 4, 5]
            assert matchable(slots + [4] * 4 + [5], incident)
            assert edges == sorted(edges)
            currents = (2, -3, 1, 1, 1, -4, 1, -3, 0, 1, 1, 2)
            net = [0] * n
            out = [0] * n
            for (u, v), current in zip(edges, currents, strict=True):
                net[u] += current
                net[v] -= current
                if current:
                    out[u if current > 0 else v] += 1
            assert net == [0] * n
            assert {v for v in range(n) if out[v] == 2} == {0, 1, 2}
            endpoint_shores = []
            for endpoint in (4, 5):
                shore = 0
                for s in shores:
                    if s & (1 << endpoint) and slack[s] == 4:
                        shore |= s
                assert shore == 7 | (1 << endpoint)
                endpoint_shores.append(shore)
            outside = endpoint_shores[0] & endpoint_shores[1]
            overlap = ((1 << n) - 1) ^ (endpoint_shores[0] | endpoint_shores[1])
            assert outside == 7 and overlap == sum(1 << v for v in (3, 6, 7))
            assert slack[outside] == 0 and slack[((1 << n) - 1) ^ overlap] == 5
        for e, (u, v) in enumerate(edges):
            expected = min(3, ranks[u], ranks[v])
            for j in range(4):
                assert matchable(slots, incident, range(3 * e, 3 * e + j)) == (j <= expected)
            if (ranks[u], ranks[v]) == (4, 4) and matchable(slots + [u] * 4 + [v], incident):
                for i in range(6):
                    for j in range(6):
                        assert matchable(slots + [u] * i + [v] * j, incident) == (
                            i <= 4 and j <= 4 and i + j <= 5)
                su = sv = 0
                for s in shores:
                    if slack[s] == 4:
                        if s >> u & 1:
                            su |= s
                        if s >> v & 1:
                            sv |= s
                assert slack[su & sv] == 0 and slack[su | sv] == 5
                x, = components(su & ~sv, data[0])
                y, = components(sv & ~su, data[0])
                assert [f for f in edges if (f[0] in x and f[1] in y) or
                        (f[0] in y and f[1] in x)] == [(u, v)]
                for cell in components(((1 << n) - 1) ^ (su | sv), data[0]):
                    neighbors = {w for c in cell for w, _ in data[0][c]}
                    assert neighbors & x and neighbors & y
                endpoint_cases += 1
        rank_cases += 1
    print(f"{name}: {count} flows, {phase_count} phase bisections, "
          f"{rank_cases} rank-five spaces, {endpoint_cases} endpoint restrictions, "
          f"{circuits} induced circuits")
    return endpoint_cases


def main():
    tetrahedron = list(combinations(range(4), 2))
    cube = [(x, x ^ (1 << i)) for x in range(8) for i in range(3) if not x & (1 << i)]
    petersen = ([(i, (i + 1) % 5) for i in range(5)]
                + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
                + [(i, i + 5) for i in range(5)])
    half = [edge for edge in tetrahedron if edge != (0, 1)] + [(0, 4), (1, 4)]
    bridge = half + [(u + 5, v + 5) for u, v in half] + [(4, 9)]
    for name, edges in [("triple edge", [(0, 1)] * 3), ("K4", tetrahedron),
                        ("cube", cube), ("Petersen", petersen)]:
        check(name, edges)
    assert check("bridged control", bridge) > 0


if __name__ == "__main__":
    main()
