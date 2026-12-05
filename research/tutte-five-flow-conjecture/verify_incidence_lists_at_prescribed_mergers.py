"""Exact checks for three-current incidence lists over F_5."""

from itertools import combinations, combinations_with_replacement, product

from verify_two_magnitude_charge_quotients import base, bipartite_matching, reach


FIELD = range(5)
TRIPLES = tuple(combinations(FIELD, 3))
ALL_SUMS = set(product(FIELD, repeat=2))


def paired_lists():
    # Subtract the right-hand current, so a pair must have distinct values.
    # A common translation of both lists simply translates the two targets.
    return {
        min(
            tuple(tuple(sorted((x + h) % 5 for x in side)) for side in (left, right))
            for h in FIELD
        )
        for left in TRIPLES
        for right in TRIPLES
    }


def check_parallel_edges():
    least = 100
    boxes = 0
    for pairs in combinations_with_replacement(sorted(paired_lists()), 3):
        options = [
            [(x, y) for x in left for y in right if x != y]
            for left, right in pairs
        ]
        counts = {}
        for assignment in product(*options):
            target = tuple(sum(coordinate) % 5 for coordinate in zip(*assignment))
            counts[target] = counts.get(target, 0) + 1
        assert counts.keys() == ALL_SUMS
        least = min(least, min(counts.values()))
        boxes += 1
    print(f"Three parallel edges: {boxes} boxes up to shifts and reordering, "
          f"25 totals each, minimum {least} assignments.")


def check_cycle_relations():
    checked = 0
    deterministic = 0
    for left, right, sums in product(TRIPLES, TRIPLES, combinations(FIELD, 2)):
        relation = {(x, y) for x, y in product(left, right) if (x + y) % 5 in sums}
        inputs = {x for x, _ in relation}
        outputs = {y for _, y in relation}
        assert min(len(inputs), len(outputs)) >= 2
        if len(relation) == 2:
            deterministic += 1
            assert len(inputs) == len(outputs) == 2
            mid_left = 3 * sum(inputs) % 5
            mid_right = 3 * sum(outputs) % 5
            assert mid_left in left and mid_right in right
            assert all((x - mid_left) % 5 == (y - mid_right) % 5 for x, y in relation)
        checked += 1
    print(f"Cycle sites: {checked} relations, {deterministic} two-pair matchings.")


def check_one_tripod():
    unit_triples = tuple(combinations(range(1, 5), 3))
    words = tuple(product(range(1, 5), repeat=3))
    counts = {0: 0, 1: 0, 2: 0}
    for lists in product(unit_triples, repeat=3):
        for t in FIELD:
            left = [w for w in product(*lists) if sum(w) % 5 == t]
            blockers = {
                y for y in words if sum(y) % 5 == t
                and all(any(a == b for a, b in zip(x, y)) for x in left)
            }
            predicted = set()
            if 3 * t % 5 == sum(map(sum, lists)) % 5:
                for y in left:
                    differences = set()
                    for values, v in zip(lists, y):
                        a, b = [x for x in values if x != v]
                        differences.add(min((a - b) % 5, (b - a) % 5))
                    if len(differences) == 1:
                        predicted.add(y)
            assert predicted == blockers
            counts[len(blockers)] += 1
    print(f"Fixed opposite word: {sum(counts.values())} list slices, "
          f"blocking support sizes {counts}.")

    checked = 0
    for a in range(1, 5):
        branch_values = ((a, 2 * a), (a, 2 * a), (-2 * a, -a))
        for end_parity in product(range(2), repeat=3):
            tips = [values[i] % 5 for values, i in zip(branch_values, end_parity)]
            lists = [
                [(x + h) % 5 for h in FIELD if all((z + h) % 5 for z in values)]
                for x, values in zip(tips, branch_values)
            ]
            for opposite in words:
                if (sum(opposite) - sum(tips)) % 5:
                    continue
                assert any(
                    (sum(new) - sum(tips)) % 5 == 0
                    and all(x != y for x, y in zip(new, opposite))
                    for new in product(*lists)
                )
                checked += 1
    print(f"One directed tripod: {checked} fixed opposite words restored.")


def check_two_path_repairs():
    pairs = tuple(combinations(range(1, 5), 2))
    pulses = {
        values: {h for h in range(1, 5) if all((v + h) % 5 for v in values)}
        for values in pairs
    }
    for amounts in pulses.values():
        for other_sum in range(1, 5):
            assert any((other_sum + h) % 5 for h in amounts)
        for second in pulses.values():
            assert any((h - k) % 5 for h in amounts for k in second)
    # At a first meeting of a mixed path with a one-magnitude path the
    # two repeated arms see both signs of a. The remaining arm runs
    # backwards in the mixed orientation. Test all tip parities.
    checked = 0
    for a in range(1, 5):
        branches = ((a, -a), (a, -a), (-2 * a, -a))
        for parity in product(range(2), repeat=3):
            tips = [v[i] % 5 for v, i in zip(branches, parity)]
            lists = [
                [(x + h) % 5 for h in FIELD if all((z + h) % 5 for z in values)]
                for x, values in zip(tips, branches)
            ]
            for opposite in product(range(1, 5), repeat=3):
                if (sum(opposite) - sum(tips)) % 5:
                    continue
                assert any((sum(z) - sum(tips)) % 5 == 0 and
                           all(x != y for x, y in zip(z, opposite))
                           for z in product(*lists))
                checked += 1
    print(f"Meeting of unlike path types: {checked} fixed opposite words restored.")


def check_side_input():
    checked = 0
    thick = 0
    unit_sets = [values for n in range(1, 5) for values in combinations(range(1, 5), n)]
    for anchor, branch, b in product(unit_sets, unit_sets, FIELD):
        allowed = [h for h in FIELD if h != b and all((x + h) % 5 for x in anchor)]
        for h, k in product(allowed, repeat=2):
            c = (k - h) % 5
            if not c or any((x + c) % 5 == 0 for x in branch):
                continue
            restored = ((b - h) % 5, (k - b) % 5, -c % 5)
            assert all(restored) and sum(restored) % 5 == 0
            assert (h + c - k) % 5 == 0
            checked += 1
            thick += len(branch) == 3
    assert thick
    print(f"Side-input routing: {checked} palette and increment choices, "
          f"including {thick} with three values on the joining path.")


def check_conditional_supports():
    # Scaling reduces all nonzero totals to 1. For each left family the
    # common agreement neighborhood is the largest possible right family.
    for total, expected in ((0, 3), (1, 4)):
        words = [w for w in product(range(1, 5), repeat=3) if sum(w) % 5 == total]
        neighbors = [
            sum(1 << j for j, y in enumerate(words) if any(a == b for a, b in zip(x, y)))
            for x in words
        ]
        full = (1 << len(words)) - 1
        intersections = [full]
        best = 0
        for mask in range(1, full + 1):
            bit = mask & -mask
            right = intersections[mask ^ bit] & neighbors[bit.bit_length() - 1]
            intersections.append(right)
            best = max(best, min(mask.bit_count(), right.bit_count()))
        assert best == expected
        print(f"Seam total {total}: {full + 1} left supports, smaller failing support at most {best}.")


def check_matching_switches():
    checked = 0
    for order in (4, 6, 8):
        for magnitude in (1, 2):
            repeats = [magnitude * (-1) ** i for i in range(order)]
            for preferred in ({1, 2}, {1, 3}):
                cut_counts = []
                for parity in (0, 1):
                    # One outer port with the fixed repeated value at every site.
                    currents = [
                        ((-2 if i % 2 == parity else 1) * repeats[i]) % 5
                        for i in range(order)
                    ]
                    for i in range(order):
                        assert (repeats[i] + currents[i] - currents[i - 1]) % 5 == 0
                    arcs = [
                        (i, (i + 1) % order) if currents[i] in preferred
                        else ((i + 1) % order, i) for i in range(order)
                    ]
                    cut_counts.append([
                        sum(bool(mask & (1 << v)) and not (mask & (1 << w))
                            for v, w in arcs)
                        for mask in range(1 << order)
                    ])
                assert cut_counts[0] == cut_counts[1]
                checked += len(cut_counts[0])
    print(f"Homogeneous matching switches: {checked} native directed cut capacities preserved.")


def check_branch_patterns():
    checks = 0
    for length in range(2, 13):
        for bits in product((0, 1), repeat=length):
            if any(a and b for a, b in zip(bits, bits[1:])):
                continue
            admissible = not any(bits) or all(a != b for a, b in zip(bits, bits[1:]))
            for initial in (1, 2, 3, 4):
                currents = {initial * (-1) ** j * (-2 if b else 1) % 5
                            for j, b in enumerate(bits)}
                assert (len(currents) <= 2) == admissible
                checks += 1
    print(f"Homogeneous branches: {checks} signed physical path patterns.")


def check_type_change_barrier():
    edges = base()
    adj = {}
    for v, w, current in edges:
        adj.setdefault(v, {})[w] = current
        adj.setdefault(w, {})[v] = -current
    types = {v: next(a for a in (1, 2) if [abs(x) for x in out.values()].count(a) == 2)
             for v, out in adj.items()}
    same_type = {v: [w for w in out if types[v] == types[w]] for v, out in adj.items()}
    maxima = [max(len(reach(same_type, v)) for v in adj if types[v] == a) for a in (1, 2)]
    assert maxima == [4, 2]

    first = next(iter(adj))
    colors = {first: 0}
    todo = [first]
    while todo:
        v = todo.pop()
        for w in adj[v]:
            if w not in colors:
                colors[w] = 1 - colors[v]
                todo.append(w)
            assert colors[w] != colors[v]
    central = [(v, w) for v, w, _ in edges if v[-1] == w[-1] == "p"]
    for v, w in central:
        rest = {z: [u for u in out if u not in (v, w)] for z, out in adj.items()
                if z not in (v, w)}
        chosen = bipartite_matching(rest, colors) | {frozenset((v, w))}
        reoriented = {}
        for z, out in adj.items():
            factor = 1 if colors[z] == 0 else -1
            reoriented[z] = {u: factor * (-2 if frozenset((z, u)) in chosen else 1)
                             for u in out}
        sign = 1 if reoriented[v][w] == adj[v][w] else -1
        assert all(sign * reoriented[z][u] == adj[z][u] for z in (v, w) for u in adj[z])
        forward = {z: [u for u, x in out.items() if sign * x > 0]
                   for z, out in reoriented.items()}
        assert all(len(reach(forward, z)) == len(adj) for z in adj)
    print(f"Base type components at most {maxima}; signed slot agreement at all "
          f"{len(central)} central edges and strong positive orientations.")


def matchings(labels):
    if not labels:
        yield ()
        return
    first, *others = labels
    for j, partner in enumerate(others):
        for rest in matchings(others[:j] + others[j + 1:]):
            yield ((first, partner),) + rest


def check_physical_branches():
    left = [(1, 2) * 4, (1, 4) * 5, (3, 1) * 3]
    branches = left + [tuple(-x % 5 for x in path) for path in left]
    # Opposite side currents at corresponding intermediate sites can be joined.
    # Old ports at the six tips have total zero; attach all merger outputs to a hub.
    shifts = [tuple(h for h in FIELD if all((x + h) % 5 for x in path))
              for path in branches]
    rows = [hs for hs in product(*shifts)
            if sum(hs[:3]) % 5 == sum(hs[3:]) % 5 == 0]
    assert all(sum(path[0] for path in bank) % 5 == 0
               for bank in (branches[:3], branches[3:]))
    covered = 0
    for pairing in matchings(list(range(6))):
        for hs in rows:
            paths = [tuple((x + h) % 5 for x in path) for path, h in zip(branches, hs)]
            sums = [(paths[i][-1] + paths[j][-1]) % 5 for i, j in pairing]
            if 0 in sums:
                continue
            assert sum(sums) % 5 == 0
            for old, new in zip(branches, paths):
                assert all(new)
                for a, b, c, d in zip(old, old[1:], new, new[1:]):
                    side = (a - b) % 5
                    assert side and (-c + d + side) % 5 == 0
            covered += 1
            break
        else:
            raise AssertionError(f"failed original pairing {pairing}")
    assert covered == 15
    print(f"Physical alternating branches: all {covered} pairings restore the closed graph.")


if __name__ == "__main__":
    check_parallel_edges()
    check_cycle_relations()
    check_branch_patterns()
    check_matching_switches()
    check_one_tripod()
    check_two_path_repairs()
    check_side_input()
    check_conditional_supports()
    check_type_change_barrier()
    check_physical_branches()
