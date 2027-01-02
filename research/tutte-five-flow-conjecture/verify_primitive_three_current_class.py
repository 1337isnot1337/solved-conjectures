#!/usr/bin/env python3
"""Exact projected partition identities for cyclic three-current transfers."""

from fractions import Fraction
from itertools import permutations, product
from math import lcm

from verify import partitions as set_partitions
from verify_connected_seven_port import indicator, partitions


def null_relations(matrix):
    """Integer vectors spanning the rational left nullspace."""
    rows = [list(map(Fraction, column)) for column in zip(*matrix)]
    width = len(matrix)
    pivots = []
    for column in range(width):
        i = len(pivots)
        pivot = next((j for j in range(i, len(rows)) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][column]
        rows[i] = [a / scale for a in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[column]:
                rows[j] = [a - row[column] * b for a, b in zip(row, rows[i])]
        pivots.append(column)
    for j in range(width):
        if j not in pivots:
            v = [Fraction(0)] * width
            v[j] = Fraction(1)
            for i, col in enumerate(pivots):
                v[col] = -rows[i][j]
            scale = lcm(*(a.denominator for a in v))
            yield tuple(int(scale * a) for a in v)


def scalar_partitions():
    for groups in set_partitions(range(3)):
        labels = [sorted(g) for g in groups]
        for periods in product((1, 2, 4), repeat=len(groups)):
            offsets = [[(0, *r) for r in product(range(q), repeat=len(g) - 1)]
                       for g, q in zip(labels, periods)]
            for pattern in product(*offsets):
                blocks = []
                for group, q, shifts in zip(labels, periods, pattern):
                    for phase in range(q):
                        blocks.append(frozenset(
                            4 * i + e for i, s in zip(group, shifts)
                            for e in range(4) if (e - s) % q == phase))
                yield frozenset(blocks)


def balanced_index(word):
    i = next(i for i, a in enumerate(word) if word.count(a) == 1)
    repeated = word[(i + 1) % 3]
    return 4 * i + (1, 3, 4, 2).index(repeated)


def recurrent_rows(state_pairs):
    transports = [tuple(4 * perm[i] + (e + shifts[i]) % 4
                        for i in range(3) for e in range(4))
                  for perm in permutations(range(3))
                  for shifts in product(range(4), repeat=3)]
    classes = set(scalar_partitions())
    assert len(classes) == 111 and len(transports) == 384
    kernels = set()
    for partition in classes:
        owner = {i: block for block in partition for i in block}
        for move in transports:
            image = {block: frozenset(move[i] for i in block) for block in partition}
            if set(image.values()) != partition or any(b == image[b] for b in partition):
                continue
            target = [image[owner[i]] for i in range(12)]
            kernels.add(tuple(24 // len(target[x]) if y in target[x] else 0
                              for x, y in state_pairs))
    return kernels


def main():
    words = [(1, *tail) for tail in product(range(1, 5), repeat=5)
             if (1 + sum(tail)) % 5 == 0]
    wire = [w for w in words if all((a + b) % 5 == 0 for a, b in zip(w, w[3:]))]
    balanced = [w for w in words if sum(w[:3]) % 5 == 0]
    state_pairs = [(balanced_index(w[:3]), balanced_index(tuple(-a % 5 for a in w[3:])))
                   for w in balanced]
    assert (len(words), len(wire), len(balanced)) == (205, 16, 36)
    generators = partitions(6)
    rows = [[indicator(w, p) for p in generators] for w in wire + balanced]
    relations = list(null_relations(rows))
    assert len(generators) == 41 and len(relations) == 22
    assert all(not any(sum(a * b for a, b in zip(v, column))
                       for column in zip(*rows)) for v in relations)

    kernels = recurrent_rows(state_pairs)
    assert len(kernels) == 682
    compatible = []
    for row in kernels:
        assert sum(row) == 72
        strongest = Fraction(0)
        impossible = False
        for v in relations:
            dot = sum(a * b for a, b in zip(v[len(wire):], row))
            if not dot:
                continue
            sign = -1 if dot > 0 else 1
            largest = max(sign * a for a in v[:len(wire)])
            if largest <= 0:
                impossible = True
                break
            strongest = max(strongest, Fraction(abs(dot), 72 * largest))
        if strongest == 0 and not impossible:
            compatible.append(row)
        else:
            assert impossible or strongest >= Fraction(1, 24)
    negation = tuple(24 if x // 4 == y // 4 and (x - y) % 4 == 2 else 0
                     for x, y in state_pairs)
    assert compatible == [negation]
    print("111 partitions, 682 fixed-class-free kernels, 22 exact linear identities")
    print("681 kernels are impossible or give at least 1/24; the last is negation")


if __name__ == "__main__":
    main()
