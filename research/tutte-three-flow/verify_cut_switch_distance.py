"""Compare optimal cut-wire switches with direct physical tail assignments."""

from collections import Counter
from itertools import combinations, product
from math import comb


def incidence_data(edges, n):
    incident = [0] * n
    for i, (u, v) in enumerate(edges):
        incident[u] |= 1 << i
        incident[v] |= 1 << i
    return incident


def socket_rows(incident, weights):
    rows = []
    for edges, count in zip(incident, weights):
        indices = [1 << i for i in range(edges.bit_length()) if edges >> i & 1]
        rows.append([sum(chosen) for chosen in combinations(indices, count)])
    return rows


def match_count(tokens, capacities, edges):
    """Count physical orientations by assigning each token one endpoint."""
    if not tokens:
        return 1
    first, *rest = tokens
    total = 0
    for endpoint in edges[first]:
        if capacities[endpoint]:
            capacities[endpoint] -= 1
            total += match_count(rest, capacities, edges)
            capacities[endpoint] += 1
    return total


def direct_optima(rows, all_edges):
    best = all_edges.bit_count() + 1
    optima = Counter()

    def visit(i, any_tails, double_tails):
        nonlocal best
        if double_tails.bit_count() > best:
            return
        if i == len(rows):
            number = double_tails.bit_count()
            if number < best:
                best = number
                optima.clear()
            optima[double_tails, all_edges ^ any_tails] += 1
            return
        for row in rows[i]:
            visit(i + 1, any_tails | row, double_tails | (any_tails & row))

    visit(0, 0, 0)
    return best, optima


def bank_support(bank, boundary, interior, rows):
    vertices = [i for i in range(len(rows)) if bank >> i & 1]
    support = set()

    def visit(i, tails):
        if i == len(vertices):
            if (tails & interior) == interior:
                support.add(tails & boundary)
            return
        for row in rows[vertices[i]]:
            if not tails & row:
                visit(i + 1, tails | row)

    visit(0, 0)
    return support


def is_pseudoforest(piece, internal):
    sub = piece
    while sub:
        if internal[sub].bit_count() > sub.bit_count():
            return False
        sub = (sub - 1) & piece
    return True


def ternary_count(edges, n):
    count = 0
    for signs in product((-1, 1), repeat=len(edges)):
        sums = [0] * n
        for (u, v), sign in zip(edges, signs):
            sums[u] += sign
            sums[v] -= sign
        count += all(value % 3 == 0 for value in sums)
    return count


def check_four_sockets():
    edges = list(combinations(range(4), 2))
    assert ternary_count(edges, 4) == 0
    pairs = 0
    for e, f in combinations(edges, 2):
        if set(e).intersection(f):
            continue
        ordinary = [edge for edge in edges if edge != e and edge != f]
        a, b = e
        c, d = f
        first = ternary_count(ordinary + [(a, c), (b, d)], 4)
        second = ternary_count(ordinary + [(a, d), (b, c)], 4)
        assert first == second > 0
        pairs += 1
    return pairs


def verify(edges, weights):
    n = len(weights)
    assert sum(weights) == len(edges)
    full = (1 << n) - 1
    all_edges = (1 << len(edges)) - 1
    incident = incidence_data(edges, n)
    capacities = [token.bit_count() - b for token, b in zip(incident, weights)]
    rows = socket_rows(incident, weights)
    internal = [
        sum(1 << i for i, (u, v) in enumerate(edges) if bank >> u & bank >> v & 1)
        for bank in range(full + 1)
    ]
    deficiencies = [
        internal[bank].bit_count() - sum(c for v, c in enumerate(capacities) if bank >> v & 1)
        for bank in range(full + 1)
    ]
    expected = max(deficiencies)
    best, actual = direct_optima(rows, all_edges)
    assert best == expected
    maximizers = [s for s, d in enumerate(deficiencies) if d == expected]
    smallest, outside = full, full
    factorizations = 0
    for s in maximizers:
        smallest &= s
        outside &= full ^ s
        factors = []
        for bank, bounds in ((s, capacities), (full ^ s, weights)):
            tokens = [i for i in range(len(edges)) if internal[bank] >> i & 1]
            choices = {}
            for chosen in combinations(tokens, best):
                factor = match_count([i for i in tokens if i not in chosen], list(bounds), edges)
                if factor:
                    choices[sum(1 << i for i in chosen)] = factor
            factors.append(choices)
        predicted = {(h, l): p * q for h, p in factors[0].items() for l, q in factors[1].items()}
        assert predicted == actual
        factorizations += 1
    if best == 1:
        for i, j in product(range(len(edges)), repeat=2):
            assert ((1 << i, 1 << j) in actual) == bool(
                internal[smallest] >> i & internal[outside] >> j & 1
            )

    bank_checks = rank_queries = compatible = balanced = repaired_balanced = 0
    quintic = all(e.bit_count() == 5 for e in incident) and set(weights) == {1, 4}
    for bank in range(full + 1):
        complement = full ^ bank
        boundary = all_edges ^ internal[bank] ^ internal[complement]
        left = bank_support(bank, boundary, internal[bank], rows)
        right = {boundary ^ mask for mask in bank_support(complement, boundary, internal[complement], rows)}
        cut_witness = any(not ((h | l) & ~boundary) for h, l in actual)
        assert bool(left and right) == cut_witness
        if all(0 < b < b + c for b, c in zip(weights, capacities)):
            if is_pseudoforest(bank, internal) and is_pseudoforest(complement, internal):
                assert cut_witness
        bank_checks += 1
        if left and right:
            distance = min((x ^ y).bit_count() for x in left for y in right)
            assert distance == 2 * best
            rank_queries += len(left) * len(right)
            compatible += 1
        if best == 1:
            splits_both = all(bool(a & bank) and bool(a & complement) for a in (smallest, outside))
            assert cut_witness == splits_both
            if quintic and sum((1 if weights[v] == 4 else -1) for v in range(n) if bank >> v & 1) == 0:
                balanced += 1
                repaired_balanced += cut_witness
    if best == 1 and quintic:
        assert balanced == comb(n, n // 2)
        assert 2 * repaired_balanced >= balanced
    return best, len(actual), factorizations, bank_checks, compatible, rank_queries


def main():
    graphs = [
        (3, [(0, 1), (0, 1), (0, 2), (1, 2)]),
        (4, list(combinations(range(4), 2))),
        (5, [(i, (i + 1) % 5) for i in range(5)] + [(0, 2), (0, 2), (1, 3)])
    ]
    fixtures = []
    for n, edges in graphs:
        degrees = [i.bit_count() for i in incidence_data(edges, n)]
        for weights in product(*(range(d + 1) for d in degrees)):
            if sum(weights) == len(edges):
                fixtures.append((edges, weights))
    edges = [(i, j) for i, j in combinations(range(8), 2) if (j - i) not in (1, 7)]
    for positive in ((0, 1, 2, 3), (0, 1, 3, 5), (0, 2, 4, 6)):
        fixtures.append((edges, [4 if v in positive else 1 for v in range(8)]))

    totals = [0] * 5
    histogram = Counter()
    for graph, weights in fixtures:
        best, *counts = verify(graph, weights)
        histogram[best] += 1
        totals = [a + b for a, b in zip(totals, counts)]
    assert set(histogram) >= {0, 1, 2}
    print(f"{check_four_sockets()} tetrahedral four-socket count identities")
    print(f"{len(fixtures)} sectors, deficiency distribution {dict(sorted(histogram.items()))}")
    print(f"{totals[0]} optimal fault pairs, {totals[1]} exact multiplicity factorizations")
    print(f"{totals[2]} cuts, {totals[3]} compatible cuts, {totals[4]} physical row comparisons")


if __name__ == "__main__":
    main()
