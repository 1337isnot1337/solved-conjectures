"""Compare the native partition formula with all subspaces of small ternary matrices."""
from itertools import combinations, product
from random import Random

from verify_two_partition_tests_for_ternary_networks import component_count, demand_count, partitions


def rank(rows, width):
    work = [list(row) for row in rows]
    count = 0
    for col in range(width):
        pivot = next((j for j in range(count, len(work)) if work[j][col] % 3), None)
        if pivot is None:
            continue
        work[count], work[pivot] = work[pivot], work[count]
        scale = work[count][col] % 3
        work[count] = [scale * a % 3 for a in work[count]]
        for j in range(count + 1, len(work)):
            coeff = work[j][col] % 3
            work[j] = [(a - coeff * b) % 3 for a, b in zip(work[j], work[count])]
        count += 1
    return count


def subspaces(n):
    for dim in range(n + 1):
        for pivots in combinations(range(n), dim):
            free = [(i, j) for i, pivot in enumerate(pivots)
                    for j in range(pivot + 1, n) if j not in pivots]
            for values in product(range(3), repeat=len(free)):
                rows = [[0] * n for _ in pivots]
                for i, j in enumerate(pivots):
                    rows[i][j] = 1
                for (i, j), x in zip(free, values):
                    rows[i][j] = x
                yield rows


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 3


def compressed_signed_targets(columns, multiplicities, rank_dim):
    reachable = {(0,) * rank_dim}
    for col, size in zip(columns, multiplicities):
        for _ in range(size):
            reachable = {tuple((a + sign*b) % 3 for a, b in zip(v, col))
                         for v in reachable for sign in (-1, 1)}
    return len(reachable)


def check(group_sizes, trials, seed):
    # Each 2- or 3-site region is an actual triangle; a singleton is a native hub.
    rng = Random(seed)
    num_banks = len(group_sizes)
    label_rows = []
    native_sites = []
    triples = []
    extra_columns = []
    bank_sites = []
    native_internal = []
    native_size = 0
    dim = num_banks - 1 + sum(size > 1 for size in group_sizes)
    for i, size in enumerate(group_sizes):
        begin = len(label_rows)
        slope = num_banks - 1 + len(extra_columns)
        bank_sites.append(list(range(begin, begin + size)))
        for h in range(size):
            position = [0] * dim
            if i:
                position[i-1] = 1
            if size > 1:
                position[slope] = h
            label_rows.append(position)
            native_sites.append(native_size+h)
        if size == 1:
            native_size += 1
        else:
            extra_columns.append(tuple(int(j == slope) for j in range(dim)))
            native_internal.extend((native_size + a, native_size + b) for a, b in ((0,1), (1,2), (2,0)))
            native_size += 3
        if size == 3:
            triples.append(bank_sites[-1])

    pairs = list(combinations(range(len(label_rows)), 2))
    columns = [tuple((a-b) % 3 for a, b in zip(label_rows[u], label_rows[v]))
               for u, v in pairs] + extra_columns
    direct_tests = []
    for space in subspaces(dim):
        support = [i for i, c in enumerate(columns) if any(dot(c, w) for w in space)]
        direct_tests.append((support, 4*len(space)))
    projected_tests = []
    mixed_tests = []
    site_cuts, bank_cuts = [], []
    joins = [pair for region in bank_sites for pair in combinations(region, 2)]
    for parts in partitions(len(label_rows)):
        count = max(parts) + 1
        crossing = [e for e,(u,v) in enumerate(pairs) if parts[u] != parts[v]]
        split = sum(len({parts[v] for v in region}) > 1 for region in bank_sites)
        rows = [[sum(parts[v] == j for v in triple) % 3 for j in range(count)]
                for triple in triples]
        projected_tests.append((crossing, 4 * (count - 1 - rank(rows, count)) - split))
        blocks = component_count(parts, joins)
        mixed_tests.append((crossing, 2*(count-1) + 2*(blocks-1), 2*(count-1) + 4*(blocks-1)))
        if count == 2:
            site_cuts.append(crossing)
            if split == 0:
                bank_cuts.append(crossing)

    packings = native_targets = connectivity_hits = added_mixed = 0
    for trial in range(trials):
        maximum = 1 + trial % 5
        wire_counts = [rng.randrange(maximum+1) for _ in pairs]
        sizes = wire_counts + [1]*len(extra_columns)
        actual_slack = min(sum(sizes[i] for i in active) - threshold
                           for active, threshold in direct_tests)
        partition_slack = min(sum(wire_counts[i] for i in crossed) - threshold
                              for crossed, threshold in projected_tests)
        assert actual_slack == partition_slack
        if 2 not in group_sizes:
            widths = [sum(wire_counts[i] for i in crossed) for crossed, _, _ in mixed_tests]
            if all(w >= t[1] for w, t in zip(widths, mixed_tests)):
                assert actual_slack == 0
                added_mixed += any(w < t[2] for w, t in zip(widths, mixed_tests))
            sx = min(sum(wire_counts[i] for i in cut) for cut in site_cuts)
            sy = min(sum(wire_counts[i] for i in cut) for cut in bank_cuts)
            if (sx >= 5 and sy >= 8) or (sx >= 4 and sy >= 14):
                connectivity_hits += 1
                assert actual_slack == 0
        if actual_slack == 0:
            packings += 1
            assert compressed_signed_targets(columns, sizes, dim) == 3**dim
            native_edges = list(native_internal)
            for copies,(u,v) in zip(wire_counts, pairs):
                native_edges.extend([(native_sites[u], native_sites[v])] * copies)
            count = demand_count(native_size, native_edges)
            assert count == 3**(native_size-1)
            native_targets += count
    return len(direct_tests), len(projected_tests), packings, native_targets, connectivity_hits, added_mixed


def cut_width(edges, sites):
    return sum((u in sites) != (v in sites) for u, v in edges)


def mincut(n, edges):
    # Keep the last site outside to enumerate each unoriented cut just once.
    return min(cut_width(edges, {i for i in range(n - 1) if mask & (1 << i)})
               for mask in range(1, 1 << (n - 1)))


def check_minimal_shores():
    # Actual triangles give the two gain-coloring profiles. In the six-site
    # shore its first label attains the lower cut bound after the wires leave.
    shore = set(range(6))
    banks = [set(range(i, i + 3)) for i in range(0, 12, 3)]
    inner_triangles = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    cases = []
    for boundary in range(5, 9):
        minimum_inside = (11 - boundary) // 2
        inner = [(u, v) for u in (1, 2) for v in (3, 4, 5)] * 3
        inner += [(0, 3)] * minimum_inside
        outer_cycle = [6, 9, 7, 10, 8, 11]
        outer = list(zip(outer_cycle, outer_cycle[1:] + outer_cycle[:1])) * 3
        boundary_at_zero = boundary // 2
        wires = inner + outer + [(0, 6)] * boundary_at_zero
        wires += [(1, 9)] * (boundary - boundary_at_zero)
        assert cut_width(wires, shore) == boundary
        assert min(cut_width(wires, bank) for bank in banks[:2]) >= 8
        assert mincut(12, wires) == 5
        assert mincut(6, inner) == minimum_inside
        attained = demand_count(6, inner_triangles + inner)
        assert attained == 3**5
        cases.append((boundary, minimum_inside, attained))
    return cases


if __name__ == "__main__":
    results = [check(sizes, 36, 375+i) for i,sizes in enumerate(((3,3), (3,3,1), (2,3,1)))]
    print("Matrix tests and subspace counts:", 108, [r[0] for r in results])
    print("Distinct tested partitions per label set:", [r[1] for r in results])
    print("Matrices packing four bases:", sum(r[2] for r in results))
    print("Balanced physical demands attained at those matrices:", sum(r[3] for r in results))
    print("Local connectivity and new two-plus-two witnesses:", sum(r[4] for r in results), sum(r[5] for r in results))
    print("Minimal shores (external width, internal label mincut, native demands):", check_minimal_shores())
