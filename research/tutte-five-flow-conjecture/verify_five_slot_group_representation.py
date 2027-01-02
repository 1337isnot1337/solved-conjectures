"""Compare physical five-flow signs, slot matchings and dual five-slot blades."""

from itertools import combinations
from random import Random

from verify_private_bisection_entropy import flows
from verify_ternary_triple_restoration import divergence


PRIME = 1000003


def reduced_rows(matrix):
    a = [row.copy() for row in matrix]
    rows = len(a)
    columns = len(a[0])
    pivots = []
    determinant = 1
    for c in range(columns):
        i = len(pivots)
        if i == rows:
            break
        winner = next((j for j in range(i, rows) if a[j][c]), None)
        if winner is None:
            continue
        if winner != i:
            a[i], a[winner] = a[winner], a[i]
            determinant = -determinant
        value = a[i][c]
        determinant = determinant * value % PRIME
        inverse = pow(value, -1, PRIME)
        a[i] = [(v * inverse) % PRIME for v in a[i]]
        for j in range(rows):
            if j != i and a[j][c]:
                factor = a[j][c]
                a[j] = [(v - factor * w) % PRIME for v, w in zip(a[j], a[i])]
        pivots.append(c)
    return a, pivots, determinant if len(pivots) == rows == columns else 0


def matching_rank(allowed, removed):
    owners = {}

    def augment(slot, seen):
        for copy in allowed[slot]:
            if copy in seen:
                continue
            seen.add(copy)
            if copy not in owners or augment(owners[copy], seen):
                owners[copy] = slot
                return True
        return False

    return sum(augment(k, set()) for k in range(len(allowed)) if k not in removed)


def slots(edges, positives):
    n = max(v for edge in edges for v in edge) + 1
    owner = []
    groups = {}
    for i in range(n):
        begin = len(owner)
        owner.extend([i] * (7 if i in positives else 2))
        if i in positives:
            groups[i] = set(range(begin + 2, begin + 7))
    allowed = [[3 * e + j for e, ends in enumerate(edges) if v in ends for j in range(3)]
               for v in owner]
    return owner, groups, allowed


def physical_signings(n, edges):
    result = set()
    lift = [0, 1, -3, 3, -1]
    count = 0
    for residues in flows(n, edges):
        div = divergence(n, edges, [lift[i] for i in residues])
        assert all(abs(v) == 5 for v in div)
        result.add(frozenset(i for i, v in enumerate(div) if v > 0))
        count += 1
    return result, count


def check_signed(n, edges, positives, physical):
    owner, groups, allowed = slots(edges, positives)
    copies = 3 * len(edges)
    baseline = matching_rank(allowed, set())
    r = len(positives) - n // 2
    assert baseline == copies
    cut = []
    for s in range(1 << n):
        ng = sum(1 if i in positives else -1 for i in range(n) if s >> i & 1)
        width = sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
        cut.append((5 * ng + 3 * width) // 2)

    rng = Random(121)
    matrix = [[rng.randrange(1, PRIME) if i in row else 0 for row in allowed]
              for i in range(copies)]
    reduced, pivots, _ = reduced_rows(matrix)
    assert len(pivots) == baseline
    free = [j for j in range(len(owner)) if j not in pivots]
    kernel = []
    for f in free:
        row = [0] * len(owner)
        row[f] = 1
        for k, p in enumerate(pivots):
            row[p] = -reduced[k][f] % PRIME
        kernel.append(row)
    assert len(kernel) == 5 * r

    def minor(rows, cols):
        return reduced_rows([[kernel[i][c] for c in cols] for i in rows])[2]

    candidates = sorted(groups)
    blades = []
    for v in candidates:
        cols = sorted(groups[v])
        blades.append([minor(rows, cols) for rows in combinations(range(5 * r), 5)])
    # Pivot columns of the transposed blade matrix are actual candidate vertices.
    _, basis, _ = reduced_rows([list(row) for row in zip(*blades)])
    representatives = {candidates[i] for i in basis}
    success = []
    for t in range(len(candidates) + 1):
        for vertices in combinations(candidates, t):
            deletion = set().union(*(groups[v] for v in vertices))
            dual_rank = len(deletion) + matching_rank(allowed, deletion) - baseline
            formula = min(g + 5 * sum(not (s >> v & 1) for v in vertices)
                          for s, g in enumerate(cut)) - min(cut)
            assert dual_rank == formula
            if t == r:
                good = dual_rank == 5 * r
                assert good == (positives.difference(vertices) in physical)
                assert good == bool(minor(range(5 * r), sorted(deletion)))
                if good:
                    success.append(frozenset(vertices))
    assert any(j <= representatives for j in success) == bool(success)
    for size in range(r):
        for fixed in combinations(candidates, size):
            external = set(fixed)
            feasible = [j for j in success if external <= j]
            assert bool(feasible) == any(j - external <= representatives for j in feasible)
    for _ in range(25):
        deleted = set(rng.sample(range(len(owner)), rng.randrange(len(owner) + 1)))
        dual_rank = len(deleted) + matching_rank(allowed, deleted) - baseline
        projected = min(g + sum(not (s >> owner[j] & 1) for j in deleted)
                        for s, g in enumerate(cut)) - min(cut)
        assert dual_rank == projected
    all_choices = []
    blade_owners = []
    for v in candidates:
        local = [j for j, vertex in enumerate(owner) if vertex == v]
        for cols in combinations(local, 5):
            all_choices.append([minor(rows, cols) for rows in combinations(range(5 * r), 5)])
            blade_owners.append(v)
    _, expanded_basis, _ = reduced_rows([list(row) for row in zip(*all_choices)])
    expanded_vertices = {blade_owners[i] for i in expanded_basis}
    assert len(expanded_basis) >= len(basis)
    assert bool(success) == any(j <= expanded_vertices for j in success)
    return len(representatives), len(success)

def check_prism_obstruction():
    ring = 6
    edges = [(i + t * ring, (i + 1) % ring + t * ring)
             for t in range(2) for i in range(ring)]
    edges.extend((i, i + ring) for i in range(ring))
    positives = {0, 1, 2, 3, 4, 6, 10}
    allocation = (1, 2, 3, 3, 3, 0, 3, 2, 1, 0, 3, 0, 3, 3, 3, 3, 3, 2)
    loads = [0] * 12
    for (u, v), x in zip(edges, allocation):
        loads[u] += x
        loads[v] += 3 - x
    assert loads == [7, 7, 7, 6, 6, 2, 6, 2, 2, 2, 6, 1]
    shores = [{2, 7, 8, 9}, {0, 1, 5, 6, 7, 8, 9, 11}, {3, 4, 5, 7, 8, 9, 10, 11}]
    assert positives <= set.union(*shores)
    for s in shores:
        assert sum((u in s) != (v in s) for u, v in edges) == 6
        assert 2 * len(positives & s) - len(s) == -2
    expanded = [(5 * i + port, 5 * i + inside)
                for i in range(12) for port in range(3) for inside in (3, 4)]
    following = [0] * 12
    for u, v in edges:
        expanded.append((5 * u + following[u], 5 * v + following[v]))
        following[u] += 1
        following[v] += 1
    signs = {5 * i + j for i in range(12) for j in range(5) if (j < 3) == (i in positives)}
    for graph, side in ((edges, positives), (expanded, signs)):
        owner, groups, allowed = slots(graph, side)
        assert 2 * len(side) - len(set(owner)) == 2
        assert matching_rank(allowed, set()) == 3 * len(graph)
        assert all(matching_rank(allowed, group) < 3 * len(graph) for group in groups.values())


if __name__ == "__main__":
    check_prism_obstruction()
    labels = list(combinations(range(5), 2))
    edges = [(i, j) for i, v in enumerate(labels) for j, w in enumerate(labels[:i])
             if set(v).isdisjoint(w)]
    n = len(labels)
    physical, count = physical_signings(n, edges)
    assert count == 240
    for side in combinations(range(n), n // 2):
        _, _, allowed = slots(edges, side)
        assert (matching_rank(allowed, set()) == 3 * len(edges)) == (frozenset(side) in physical)
    large_side = frozenset(i for i, v in enumerate(labels) if 0 not in v)
    first = check_signed(n, edges, large_side, physical)
    assert first == (1, 6)
    second = check_signed(n, edges, large_side.union({0}), physical)
    print(f"{count} physical flows, all 252 bisections, group bases and integral ranks checked")
    print(f"Representative vertices and successful corrections at excess two/four: {first}, {second}")
