#!/usr/bin/env python3
"""Exact path-face certificates. Standard library only; no flow conjecture assumed."""

from collections import Counter
from itertools import product

from verify import balanced, parse_partition, partitions


def matrix_rank_mod(matrix, prime=1009):
    a = [[x % prime for x in row] for row in matrix]
    rank = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inverse = pow(a[rank][j], -1, prime)
        a[rank] = [(x * inverse) % prime for x in a[rank]]
        for i in range(rank + 1, len(a)):
            scale = a[i][j]
            if scale:
                a[i] = [(x - scale * y) % prime for x, y in zip(a[i], a[rank])]
        rank += 1
        if rank == len(a):
            break
    return rank


def determinant(matrix):
    a = [list(row) for row in matrix]
    previous, sign = 1, 1
    for k in range(len(a) - 1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        value = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = value * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = value
    return sign * a[-1][-1]


def respects_cut(partition, cut):
    return all(not (block & cut) or block <= cut for block in partition)


def census(n, expected_full, expected_restricted, minor_rows):
    traces = [(1, *tail) for tail in product(range(1, 5), repeat=n - 1)
              if (1 + sum(tail)) % 5 == 0]
    generators = [p for p in partitions(range(n)) if all(len(b) >= 2 for b in p)]
    matrix = [[int(balanced(s, p)) for p in generators] for s in traces]
    tree = [all(sum(s[:j]) % 5 for j in range(2, n - 1)) for s in traces]
    cuts = [frozenset(range(j)) for j in range(2, n - 1)]
    basis = [p for p in generators if any(respects_cut(p, cut) for cut in cuts)]
    columns = [[int(balanced(s, p)) for p in basis] for s in traces]
    assert all(not tree[i] or not any(row) for i, row in enumerate(columns))
    assert matrix_rank_mod(matrix) == expected_full
    assert matrix_rank_mod([row for row, hit in zip(matrix, tree) if hit]) == expected_restricted
    assert len(basis) == expected_full - expected_restricted
    assert determinant([columns[i] for i in minor_rows]) == -1
    invariant_dimension = (4**n + 10 * 2**n + 20 + 44 * (-1)**n) // 120
    assert invariant_dimension == expected_full
    assert sum(tree) == 3 ** (n - 2)
    print(n, 'ports:', len(traces), 'normalized boundaries;', len(generators),
          'partition columns; full/restriction ranks', expected_full, expected_restricted,
          '; face basis', len(basis), '; minor determinant -1')
    return traces, basis, columns


def six_port_values(traces, basis, columns):
    names = ('01|34|25', '01|24|35', '12|03|45', '02|13|45',
             '01|23|45', '0123|45', '012|345', '01|2345')
    assert basis == [parse_partition(name) for name in names]
    assert [int(balanced((1, 1, 3, 1, 1, 3), p)) for p in basis] == [0, 0, 0, 0, 0, 0, 1, 0]
    # Columns are (a,b,c,d,e,f,g,h). All inequalities in the note are
    # exactly the nonzero evaluation row types, not a sampled coefficient test.
    observed = Counter(tuple(row) for row in columns if any(row))
    expected = Counter({(0, 0, 0, 0, 0, 0, 1, 0): 36})
    for a, b, count in ((0, 0, 16), (1, 0, 8), (0, 1, 8), (1, 1, 4)):
        expected[a, b, 0, 0, 0, 0, 0, 1] += count
        expected[0, 0, a, b, 0, 1, 0, 0] += count
    for a, b, acount in ((0, 0, 2), (1, 0, 1), (0, 1, 1)):
        for c, d, ccount in ((0, 0, 2), (1, 0, 1), (0, 1, 1)):
            expected[a, b, c, d, 1, 1, 0, 1] += acount * ccount
    assert observed == expected
    assert sum(observed.values()) == 124


def four_boundaries():
    return [s for s in product(range(1, 5), repeat=4) if sum(s) % 5 == 0]


def restore_six(partition, s):
    total = 0
    for x0, x4 in product(range(1, 5), repeat=2):
        x1, x5 = (s[0] - x0) % 5, (s[3] - x4) % 5
        if x1 and x5:
            total += balanced((x0, x1, s[1], s[2], x4, x5), partition)
    return total


def restore_seven(partition, s):
    total = 0
    for x0, x5, x6 in product(range(1, 5), repeat=3):
        x1 = (s[0] - x0) % 5
        x4 = (s[3] - x5 - x6) % 5
        if x1 and x4 and (x5 + x6) % 5:
            total += balanced((x0, x1, s[1], s[2], x4, x5, x6), partition)
    return total


def main():
    six = census(6, 40, 32, (3, 26, 47, 85, 153, 155, 157, 162))
    six_port_values(*six)
    seven = census(7, 147, 120,
                   (0, 13, 34, 44, 72, 82, 102, 104, 106, 111, 160, 193,
                    226, 236, 314, 347, 615, 616, 617, 618, 619, 621, 625,
                    628, 629, 635, 654))
    pairing = parse_partition('01|23')
    middle = parse_partition('012|345')
    witness = parse_partition('012|35|46')
    assert witness in seven[1]
    for s in four_boundaries():
        target = 9 * balanced(s, pairing)
        for p in six[1]:
            assert restore_six(p, s) == (target if p == middle else 0)
        assert restore_seven(witness, s) == target
    print('All six-port value types and contractions checked exactly.')
    print('Seven-port positive partition witness contracts to 9D, not a multiple of 27D.')
    print('These are local identities, not a proof of universal nonvanishing.')


if __name__ == '__main__':
    main()
