"""Check the path witnesses against actual ternary flows and physical circuits."""

from collections import Counter, defaultdict
from itertools import combinations, product

from verify_nonlinear_puncture_superposition import forest_order
from verify_paired_puncture_flows import flows, graph_cycles


def unit_circuit(n, edges, mask):
    selected = [edge for i, edge in enumerate(edges) if mask & (1 << i)]
    row = next(row for row, support in flows(n, tuple(selected)) if support.bit_count() == len(selected))
    values = iter(row)
    return tuple(next(values) if mask & (1 << i) else 0 for i in range(len(edges)))


def holes(row):
    return sum(1 << i for i, x in enumerate(row) if x == 0)


def check_circuit(red, blue, e, g, circuit, all_rows, by_support, circuits, shortest, counts):
    if circuit[e] != red[e]:
        circuit = tuple(-x % 3 for x in circuit)
    fe = tuple((a+b) % 3 for a, b in zip(red, blue))
    fg = tuple((a-b) % 3 for a, b in zip(red, blue))
    assert holes(fe) == 1 << e and holes(fg) == 1 << g
    path = sum(1 << i for i, x in enumerate(circuit) if x and i != e)
    masks = []
    for sign in (1, -1):
        h = tuple((x+sign*y) % 3 for x, y in zip(fe, circuit))
        assert h in all_rows
        marked = holes(h)
        assert marked and marked & ~path == 0
        masks.append(marked)
        product_flow = tuple(x*y*z % 3 for x, y, z in zip(fe, fg, h))
        corrected = tuple((x+(circuit[e] if sign == -1 and i == e else 0)) % 3
                          for i, x in enumerate(product_flow))
        assert corrected == tuple((a+sign*z-b) % 3 for a, b, z in zip(red, blue, circuit))
        assert corrected in all_rows
        if shortest:
            forest = marked | (1 << e) | (1 << g)
            assert all(c & ~forest for c in circuits)
    backward, forward = masks
    assert backward ^ forward == path and not backward & forward
    red_mask = sum(1 << i for i, x in enumerate(red) if x)
    remaining = red_mask & ~(forward | (1 << e))
    fixed = [i for i in range(len(red)) if backward & (1 << i)]
    responses = [row for row in by_support[remaining] if all(row[i] == circuit[i] for i in fixed)]
    assert responses and {row[g] for row in responses} == {red[g]}
    assert any(c & (1 << g) and c & backward and not c & ~remaining for c in circuits)
    counts["circuits"] += 1
    counts["shortest"] += shortest
    counts["fixed_responses"] += len(responses)
    counts["multiple_backward"] += len(fixed) > 1


def check_graph(n, edges):
    inventory = flows(n, edges)
    full = (1 << len(edges)) - 1
    by_support = defaultdict(list)
    for row, mask in inventory:
        by_support[mask].append(row)
    assert not by_support[full]
    all_rows = {row for row, _ in inventory}
    circuits = {mask: unit_circuit(n, edges, mask) for mask in graph_cycles(n, edges)}
    stats = Counter()
    for i, j in combinations(range(len(edges)), 2):
        incident = bool(set(edges[i]) & set(edges[j]))
        for f, h in product(by_support[full ^ (1 << i)], by_support[full ^ (1 << j)]):
            has_nonseries = False
            for phase in (1, -1):
                red = tuple(2*(x+phase*y) % 3 for x, y in zip(f, h))
                blue = tuple((x-y) % 3 for x, y in zip(f, red))
                support = sum(1 << e for e, x in enumerate(red) if x)
                for deletion in (1 << i, 1 << j, (1 << i) | (1 << j)):
                    assert not by_support[support & ~deletion]
                    stats["marked_deletions"] += 1
                options = [(c, e, g) for e, g in ((i, j), (j, i)) for c in circuits
                           if not c & ~support and c & (1 << e) and not c & (1 << g)]
                if not options:
                    continue
                has_nonseries = True
                length = min(c.bit_count() for c, _, _ in options)
                for mask, e, g in options:
                    aligned_blue = blue if e == i else tuple(-x % 3 for x in blue)
                    shortest = mask.bit_count() == length
                    check_circuit(red, aligned_blue, e, g, circuits[mask], all_rows,
                                  by_support, circuits, shortest, stats)
            if incident:
                assert has_nonseries
            if has_nonseries:
                stats["incident_pairs" if incident else "disjoint_pairs"] += 1
    return stats


def check_flowable_control():
    edges = tuple(combinations(range(6), 2))
    witnesses = [tuple(map(int, s)) for s in ("111120112112121", "121111102111211",
                                              "121111120111122")]
    first, second, alternative = witnesses
    full = (1 << len(edges)) - 1
    complete = [row for row, mask in flows(6, edges) if mask == full]
    circuit_mask = sum(1 << edges.index(edge) for edge in ((1, 2), (1, 3), (2, 3)))
    circuit = unit_circuit(6, edges, circuit_mask)
    siblings = [tuple((x+s*y) % 3 for x, y in zip(first, circuit)) for s in (1, -1)]
    assert {holes(row) for row in siblings} == {1 << edges.index((1, 3)), 1 << edges.index((2, 3))}

    def common_rule_outputs(third):
        classes = defaultdict(list)
        for i, col in enumerate(zip(first, second, third)):
            if all(col):
                signature = tuple(x*col[0] % 3 for x in col)
                classes[signature].append((i, col[0]))
        return {row for row in complete if all(len({row[i]*s % 3 for i, s in positions}) == 1
                                               for positions in classes.values())}

    assert len(complete) == 80
    assert all(not common_rule_outputs(third) for third in siblings)
    alternatives = len(common_rule_outputs(alternative))
    assert alternatives > 0
    print(f"K6: checked all {len(complete)} full flows; original third witness admits {alternatives}, "
          "each circuit witness admits zero.")

    red = tuple(2*(x+y) % 3 for x, y in zip(first, second))
    blue = tuple(2*(x-y) % 3 for x, y in zip(first, second))
    old_marks = holes(first) | holes(second)
    left = [row for row, mask in flows(6, edges) if not mask & holes(red)]
    right = [row for row, mask in flows(6, edges) if not mask & holes(blue)]
    counts = Counter()
    for new_red, new_blue in product(left, right):
        third = tuple((x+y) % 3 for x, y in zip(new_red, new_blue))
        if forest_order(6, edges, old_marks | holes(third)) is None:
            continue
        actual = common_rule_outputs(third)
        candidates = {tuple((s*x+t*y) % 3 for x, y in zip(r, b))
                      for r, b, s, t in product((red, new_red), (blue, new_blue), (1, -1), (1, -1))}
        assert actual == {row for row in candidates if all(row)}
        counts["tested"] += 1
        counts["positive"] += bool(actual)
        counts["positive_with_punctured_third"] += bool(actual and holes(third))
        if holes(new_red) & ~holes(red) & ~old_marks and holes(new_blue) & ~holes(blue) & ~old_marks:
            assert not actual
            counts["holes_in_both_colors"] += 1
    assert counts["tested"] and counts["holes_in_both_colors"] and counts["positive"]
    print("Independent two-color tests:", dict(counts))


if __name__ == "__main__":
    wheel = tuple((i, (i+1) % 5) for i in range(5)) + tuple((i, 5) for i in range(5))
    prism = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5))
    fixtures = [(4, tuple(combinations(range(4), 2))), (6, wheel), (6, prism)]
    counts = Counter()
    for n, graph in fixtures:
        counts.update(check_graph(n, graph))
    assert all(counts[k] for k in ("incident_pairs", "disjoint_pairs", "shortest", "multiple_backward"))
    print(f"{len(fixtures)} physical controls: {dict(counts)}")
    check_flowable_control()
