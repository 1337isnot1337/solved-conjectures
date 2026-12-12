"""Check the correction bounds, all projective-plane boundary words, and cut compression."""

from itertools import combinations, product

from verify_two_wire_sign_exchange import orientable


def check_phase_bounds():
    tables = overflow = 0
    for q in range(1, 18):
        for pp, pm, mp in combinations(range(q + 3), 3):
            # Four cell sizes from three separators in a row of q marks.
            cells = (pp, pm - pp - 1, mp - pm - 1, q + 2 - mp)
            same_plus, plus_minus, minus_plus, same_minus = cells
            port_sum = same_plus + plus_minus - minus_plus - same_minus
            prescribed = same_plus - plus_minus + minus_plus - same_minus
            if prescribed % 3:
                continue
            t = prescribed // 3
            for fp, fm in product(range(9), repeat=2):
                total = port_sum + 2 * (fp - fm)
                if total % 5:
                    continue
                original_b = total // 5
                f = fp + fm
                budgets = []
                all_matched_costs = []
                for phase in (1, -1):
                    b = phase * original_b
                    interior_sum = b - phase * port_sum
                    owner_changes = (plus_minus + minus_plus if phase == 1
                                     else same_plus + same_minus)
                    interior_changes = abs(interior_sum + 2 * t) // 2
                    assert interior_sum % 2 == 0
                    assert interior_changes <= (11 * q + 3 * f) // 15
                    all_matched_costs.append(f + 4 * owner_changes + 5 * interior_changes)
                    assert (t - b) % 2 == 0
                    r = abs(t - b) // 2
                    bad_plus, bad_minus = ((minus_plus, plus_minus) if phase == 1
                                           else (same_plus, same_minus))
                    mismatches = bad_plus + bad_minus
                    if r == 0:
                        budgets.append(f + mismatches)
                        continue
                    delta = 1 if t > b else -1
                    favorable = bad_plus if delta == 1 else bad_minus
                    ports = (q + 3 * delta * t) // 2
                    if r > ports:
                        original_majority = -delta * phase
                        majority_edges = fp if original_majority == 1 else fm
                        assert 2 * majority_edges >= 5 * (r - ports)
                        overflow += 1
                    estimate = f + mismatches + 5 * r - 2 * min(r, favorable)
                    assert estimate <= f + max(mismatches + 3 * r, abs(t) + f)
                    budgets.append(estimate)
                assert min(budgets) <= q + 2 * f
                assert min(all_matched_costs) <= 4 * q + 2 * f
                tables += 1
    assert overflow > 0
    return tables, overflow


def check_projective_plane():
    difference_set = (0, 1, 4, 14, 16)
    differences = {(x - y) % 21 for x in difference_set for y in difference_set if x != y}
    assert differences == set(range(1, 21))
    lines = [{(j + x) % 21 for x in difference_set} for j in range(21)]
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    # The common-neighbor matrix is 4I + J. Thus the first nontrivial
    # Laplacian eigenvalue of the original incidence graph is three.
    # Each cyclic side of the punctured graph has at least six sites.
    assert all(3 * size * (42 - size) > (10 + 5) * 42 for size in range(6, 21))
    ports = sorted(lines[-1])
    edges = [(p, 21 + j) for j, line in enumerate(lines[:-1]) for p in line]
    neighbors = [set() for _ in range(41)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(not (neighbors[a] & neighbors[b]) and b not in neighbors[a]
               for a, b in combinations(ports, 2))
    words = corrected = 0
    for word in product((-1, 1), repeat=len(ports)):
        if sum(word) % 3:
            continue
        t = sum(word) // 3
        x = dict(zip(ports, word))
        for phase in (1, -1):
            base = [phase if v < 21 else -phase for v in range(41)]
            delta = t - sum(base)
            assert abs(delta) in (0, 2)
            candidates = ([v for v in ports if x[v] == delta // 2 and base[v] == -x[v]]
                          if delta else [None])
            assert candidates
            for flipped in candidates:
                signs = base.copy()
                if flipped is not None:
                    signs[flipped] *= -1
                    corrected += 1
                demands = [3 * sign - x.get(v, 0) for v, sign in enumerate(signs)]
                tails = [(len(neighbors[v]) + d) // 2 for v, d in enumerate(demands)]
                assert sum(tails) == len(edges)
                assert orientable(edges, tails)
        words += 1
    return words, corrected


def check_even_wheel():
    edges = [(i, (i + 1) % 4) for i in range(4)] + [(i, 4) for i in range(4)]
    reached = set()
    for currents in product((-1, 1), repeat=8):
        boundary = [0] * 5
        for (u, v), z in zip(edges, currents):
            boundary[u] += z
            boundary[v] -= z
        reached.add(tuple(v % 3 for v in boundary))
    expected = {b for b in product(range(3), repeat=5) if sum(b) % 3 == 0}
    assert reached == expected
    return len(reached)


def cut_profiles(arcs, n, terminals):
    costs, minimizers = {}, {}
    for mask in range(1 << n):
        key = tuple(mask >> t & 1 for t in terminals)
        cost = sum(c for u, v, c in arcs if mask >> u & 1 and not mask >> v & 1)
        if key not in costs or cost < costs[key]:
            costs[key], minimizers[key] = cost, mask
    return costs, minimizers


def check_cut_compression():
    # Unequal directional capacities and an edge with equal capacities.
    edges = [(i, (i + 1) % 9) for i in range(9)] + [(1, 4), (3, 7), (6, 0)]
    terminals = (0, 3, 6)
    tested = reductions = 0
    for signs in product((-1, 1), repeat=4):
        phase = list(signs) + [-1, 1, 1, -1, 1]
        arcs = []
        for u, v in edges:
            preliminary = 3 * (phase[u] - phase[v]) // 2
            arcs.extend(((u, v, 5 - preliminary), (v, u, 5 + preliminary)))
        costs, witnesses = cut_profiles(arcs, 9, terminals)
        blocks = [{v} for v in range(9)]
        for u, v in edges:
            if u in terminals or v in terminals:
                continue
            if all((m >> u & 1) == (m >> v & 1) for m in witnesses.values()):
                left = next(b for b in blocks if u in b)
                right = next(b for b in blocks if v in b)
                if left is not right:
                    left.update(right)
                    blocks.remove(right)
        reductions += int(len(blocks) < 9)
        owner = {v: i for i, block in enumerate(blocks) for v in block}
        aggregated = {}
        for u, v, c in arcs:
            ends = owner[u], owner[v]
            if ends[0] != ends[1]:
                aggregated[ends] = aggregated.get(ends, 0) + c
        for clip in (3, 11, 50):
            quotient = [(u, v, min(c, clip)) for (u, v), c in aggregated.items()]
            compressed, _ = cut_profiles(quotient, len(blocks), [owner[t] for t in terminals])
            assert all(min(clip, compressed[a]) == min(clip, c) for a, c in costs.items())
            tested += len(costs)
    assert reductions > 0
    return tested


if __name__ == "__main__":
    tables, overflow = check_phase_bounds()
    words, corrected = check_projective_plane()
    cuts = check_cut_compression()
    wheel = check_even_wheel()
    print(f"{tables} correction tables, including {overflow} overflowing phase choices")
    print(f"{words} balanced words and {corrected} one-flip orientations on 41 physical sites")
    print(f"{wheel} distinct prescribed vertex boundaries on the even wheel")
    print(f"{cuts} directional terminal cut comparisons after contraction and clipping")
