"""Replay the matched divergences and the physical two-segment count identity."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def nowhere_zero_cycle_count(order, edges, modulus):
    """Choose chord currents, then solve conservation from tree leaves to root."""
    adjacency = [[] for _ in range(order)]
    for index, (tail, head) in enumerate(edges):
        adjacency[tail].append((head, index))
        adjacency[head].append((tail, index))
    sites = [0]
    parents = {0: None}
    tree_edges = set()
    for site in sites:
        for neighbor, edge in adjacency[site]:
            if neighbor not in parents:
                parents[neighbor] = site
                tree_edges.add(edge)
                sites.append(neighbor)
    assert len(sites) == order
    chords = [edge for index, edge in enumerate(edges) if index not in tree_edges]
    total = 0
    for values in product(range(1, modulus), repeat=len(chords)):
        divergence = [0] * order
        for (tail, head), value in zip(chords, values):
            divergence[tail] += value
            divergence[head] -= value
        for site in reversed(sites[1:]):
            if divergence[site] % modulus == 0:
                break
            divergence[parents[site]] += divergence[site]
        else:
            assert divergence[0] % modulus == 0
            total += 1
    return total


def fraction_rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for column in sorted(basis):
            multiple = row[column]
            row = [a - multiple * b for a, b in zip(row, basis[column])]
        pivot = next((index for index, value in enumerate(row) if value), None)
        if pivot is not None:
            basis[pivot] = [value / row[pivot] for value in row]
    return len(basis)


def audit(modulus):
    # K4 has no full ternary flow. The same physical graph has a full five-flow.
    edges = list(combinations(range(4), 2))
    matching = [(0, 1), (2, 3)]
    sector = Counter()
    demands = Counter()
    for values in product(range(modulus), repeat=len(edges)):
        divergence = [0] * 4
        zeros = []
        for edge, value in zip(edges, values):
            tail, head = edge
            divergence[tail] += value
            divergence[head] -= value
            if value == 0:
                zeros.append(edge)
        if not any(value % modulus for value in divergence):
            if all(edge in matching for edge in zeros):
                mask = sum(1 << matching.index(edge) for edge in zeros)
                sector[mask] += 1
        if not zeros and all((divergence[a] + divergence[b]) % modulus == 0
                             for a, b in matching):
            demands[tuple(divergence[a] % modulus for a, _ in matching)] += 1

    count_full = modulus == 5
    assert (sector[0] > 0) == count_full
    assert all(sector[mask] > 0 for mask in (1, 2, 3))
    for word in product(range(modulus), repeat=2):
        mask = sum(1 << index for index, value in enumerate(word) if value)
        assert (demands[word] > 0) == (bool(mask) or count_full)
        assert demands[word] >= sector[mask]

    ordinary = [edge for edge in edges if edge not in matching]
    matrix = []
    for left in range(4):
        row = []
        for right in range(4):
            expanded = ordinary.copy()
            for i, (a, b) in enumerate(matching):
                middle = 4 + i
                expanded.extend([(a, middle)] * (1 + ((left >> i) & 1)))
                expanded.extend([(middle, b)] * (1 + ((right >> i) & 1)))
            observed = nowhere_zero_cycle_count(6, expanded, modulus)
            weight = Fraction((modulus - 1) ** 2, (modulus - 2) ** 2)
            predicted = sum(weight ** mask.bit_count() * sector[mask]
                            for mask in range(4) if mask & (left & right) == mask)
            normalized = Fraction(observed, (modulus - 2) ** (left.bit_count()
                                                              + right.bit_count()))
            assert normalized == predicted
            row.append(normalized)
        matrix.append(row)
    rank = fraction_rank(matrix)
    assert rank == 3 + int(count_full)
    print(f"F{modulus}: {len(demands)} matched demands, 16 wire closures, rank {rank}")


if __name__ == "__main__":
    audit(3)
    audit(5)
