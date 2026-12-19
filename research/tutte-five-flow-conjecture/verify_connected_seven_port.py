#!/usr/bin/env python3
"""Exact fixed-support certificate; stdlib only, no optimizer or graph census."""

from itertools import product


def partitions(n):
    result = []

    def visit(i, blocks):
        if i == n:
            if all(len(block) >= 2 for block in blocks):
                result.append(tuple(tuple(block) for block in blocks))
            return
        for block in blocks:
            block.append(i)
            visit(i + 1, blocks)
            block.pop()
        blocks.append([i])
        visit(i + 1, blocks)
        blocks.pop()

    visit(0, [])
    return result


def indicator(state, partition):
    return int(all(sum(state[i] for i in block) % 5 == 0
                   for block in partition))


def named_partition(name):
    return tuple(tuple(int(i) - 1 for i in block) for block in name.split('|'))


def rank_mod(matrix, prime=1009):
    rows = [[entry % prime for entry in row] for row in matrix]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][column], -1, prime)
        rows[rank] = [(entry * inverse) % prime for entry in rows[rank]]
        for i in range(rank + 1, len(rows)):
            scale = rows[i][column]
            if scale:
                rows[i] = [(a - scale * b) % prime
                           for a, b in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def main():
    states = [(1, *tail) for tail in product(range(1, 5), repeat=6)
              if (1 + sum(tail)) % 5 == 0]
    generators = partitions(7)
    matrix = [[indicator(state, partition) for partition in generators]
              for state in states]
    assert len(states) == 819 and len(generators) == 162

    names = ['17|23456', '17|26|345', '16|27|345',
             '17|236|45', '17|246|35', '17|256|34',
             '167|2345', '167|23|45', '167|24|35', '167|25|34']
    columns = [[indicator(state, named_partition(name)) for state in states]
               for name in names]
    a = [u - v for u, v in zip(columns[0], columns[1])]
    c = columns[2]
    x = [u + v for u, v in zip(a, c)]
    assert set(a) <= {0, 1} and set(c) <= {0, 1}
    assert all(u * v == 0 for u, v in zip(a, c))
    assert set(x) == {0, 1} and sum(x) == 204

    raw_rows = {}
    for i, state in enumerate(states):
        raw_rows.setdefault(state[:5], []).append(i)
    assert len(raw_rows) == 256
    assert sum(sum(boundary) % 5 == 0 for boundary in raw_rows) == 51
    for boundary, indices in raw_rows.items():
        beta = sum(boundary) % 5
        assert len(indices) == (4 if beta == 0 else 3)
        assert sum(x[i] for i in indices) == int(beta != boundary[0])
        if beta == 0:
            expected_q = boundary[0] if (boundary[0] + boundary[1]) % 5 else boundary[1]
            assert [states[i][5] for i in indices if x[i]] == [expected_q]

    blank = [sum(state[:5]) % 5 == state[0] for state in states]
    assert sum(blank) == 156
    allowed = [bool(value or empty) for value, empty in zip(x, blank)]
    forbidden = [row for row, keep in zip(matrix, allowed) if not keep]
    assert len(forbidden) == 459
    basis_columns = [x, c, *columns[3:]]
    basis_rows = list(map(list, zip(*basis_columns)))
    assert len(basis_columns) == 9
    assert all(keep or not any(row) for keep, row in zip(allowed, basis_rows))
    assert (4**7 + 10 * 2**7 + 20 - 44) // 120 == 147
    assert rank_mod(matrix) == 147
    assert rank_mod(forbidden) == 138
    assert rank_mod(basis_rows) == 9

    # On an old empty row, the first five columns vanish, while the
    # four S167 x W4 columns have identical values for all three outputs.
    for boundary, indices in raw_rows.items():
        if sum(boundary) % 5 != boundary[0]:
            continue
        assert all(not any(basis_rows[i][:5]) for i in indices)
        assert len({tuple(basis_rows[i][5:]) for i in indices}) == 1
    assert rank_mod([row[5:] for row, empty in zip(basis_rows, blank) if empty]) == 4

    # Path port groups (1,7)|6|2|5|(3,4). Unlike the earlier path,
    # its 167 split also kills all four blank-row factors.
    cuts = [(0, 6), (0, 5, 6), (0, 1, 5, 6), (2, 3)]
    cap = [int(all(sum(state[i] for i in cut) % 5 for cut in cuts))
           for state in states]
    assert sum(cap) == 3**5
    assert all(not hit or not any(row) for hit, row in zip(cap, basis_rows))
    print('819 states;162 partition columns;256 raw rows;51 balanced rows.')
    print('Exact ranks modulo1009: full147, forbidden138, supported basis9.')
    print('The blank-row factors and whole-nine-dimensional path annihilator pass.')
    print('Every fixed-output completion is excluded; arbitrary coupled responses remain open.')


if __name__ == '__main__':
    main()
