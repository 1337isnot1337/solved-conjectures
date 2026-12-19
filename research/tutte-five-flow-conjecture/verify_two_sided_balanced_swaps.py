"""Check two-sided balanced swaps with physical slot matching and signed shores."""

from itertools import combinations, product
from random import Random

from verify_five_slot_group_representation import PRIME, matching_rank, reduced_rows, slots


def deficiency(edges, positives):
    _, _, allowed = slots(edges, positives)
    return 3 * len(edges) - matching_rank(allowed, set())


def bank_pair(permutation):
    edges = []
    sockets = []
    positive = set()
    for bank in (0, 1):
        center = 10 * bank
        if bank == 0:
            positive.add(center)
        owners = []
        for j in range(3):
            t = center + 1 + 3 * j
            edges.extend(((center, t), (t, t + 1), (t, t + 2), (t + 1, t + 2)))
            positive.update((t + 1, t + 2) if bank == 0 else (t,))
            owners.extend((t + 1, t + 2))
        sockets.append(owners)
    edges.extend((sockets[0][i], sockets[1][j]) for i, j in enumerate(permutation))
    return edges, positive


def all_one_swaps(edges, positive):
    vertices = {v for edge in edges for v in edge}
    return {(p, q) for p in positive for q in vertices - positive
            if deficiency(edges, positive - {p} | {q}) == 0}


def check_banks():
    for permutation in (tuple(range(6)), (1, 2, 3, 4, 5, 0)):
        edges, positive = bank_pair(permutation)
        assert deficiency(edges, positive) == 1
        passes = all_one_swaps(edges, positive)
        # A two-bank exact cover consists of a pair of parallel seams.
        criterion = any(permutation[i] ^ 1 == permutation[i ^ 1] for i in range(6))
        assert bool(passes) == criterion
    negative = set(range(20)) - positive
    twice = next((p, q) for p in combinations(sorted(positive), 2)
                 for q in combinations(sorted(negative), 2)
                 if deficiency(edges, positive.difference(p).union(q)) == 0)
    return twice


def nullspace(matrix):
    a, pivots, _ = reduced_rows(matrix)
    for f in range(len(matrix[0])):
        if f in pivots:
            continue
        row = [0] * len(matrix[0])
        row[f] = 1
        for i, p in enumerate(pivots):
            row[p] = -a[i][f] % PRIME
        yield row


def check_residual_pairing(edges):
    positive = {0, 1, 2, 5, 7}
    vertices = set(range(10))
    _, groups, allowed = slots(edges, vertices)
    mandatory = set(range(len(allowed))) - set.union(*groups.values())
    old = mandatory | set.union(*(groups[v] for v in positive))
    rng = Random(17)
    n = 3 * len(edges)
    columns = [[rng.randrange(1, PRIME) if j in row else 0 for j in range(n)] for row in allowed]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % PRIME

    cokernel = list(nullspace([columns[j] for j in sorted(old)]))
    assert len(cokernel) == deficiency(edges, positive) == 4
    tests = {}
    for p in positive:
        ann = list(nullspace([columns[j] for j in sorted(old - groups[p])]))
        if len(ann) == 5:
            tests[p] = next(u for u in ann if any(dot(u, columns[j]) for j in groups[p]))
    vectors = {}
    for q in vertices - positive:
        fresh = [columns[j] for j in sorted(groups[q])]
        quotient = [[dot(u, c) for c in fresh] for u in cokernel]
        kernel = list(nullspace(quotient))
        if len(kernel) == 1:
            vectors[q] = [dot(kernel[0], row) for row in zip(*fresh)]
    pairs = {(p, q) for p in tests for q in vectors if dot(tests[p], vectors[q])}
    assert len(tests) * len(vectors) == 12 and len(pairs) == 6
    assert pairs == all_one_swaps(edges, positive)


def check_saturated():
    m = 5
    edges = [(i + t * m, (i + 1) % m + t * m) for i in range(m) for t in range(2)]
    edges.extend((i, i + m) for i in range(m))
    positive = {0, 1, 2, 5, 6}
    full = set(range(2 * m))
    check_residual_pairing(edges)
    assert deficiency(edges, positive) == 5
    bad = []
    for s in range(1 << (2 * m)):
        bank = {i for i in full if s >> i & 1}
        width = sum((u in bank) != (v in bank) for u, v in edges)
        if 5 * (2 * len(bank & positive) - len(bank)) + 3 * width < 0:
            bad.append(bank)
    outgoing = positive - set.union(*bad)
    incoming = (full - positive) & set.intersection(*bad)
    assert set(product(outgoing, incoming)) == all_one_swaps(edges, positive) == {(1, 8)}


if __name__ == "__main__":
    cube = [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < i ^ bit]
    proper = {i for i in range(8) if i.bit_count() % 2 == 0}
    predicted = {(u, v) if u in proper else (v, u) for u, v in cube}
    assert all_one_swaps(cube, proper) == predicted
    check_saturated()
    pair = check_banks()
    print("Saturated cut tests, unrestricted swaps on both twenty-vertex banks,")
    print(f"and a successful two-swap repair of the one-circuit bank checked: {pair}")
