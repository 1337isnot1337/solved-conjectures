#!/usr/bin/env python3
"""Count the five-flow transition matrices of two cubic hexagonal layers."""

from itertools import product


def transfer(port_order, total):
    triples = [x for x in product(range(1, 5), repeat=3) if sum(x) % 5 == total]
    matrix = []
    for left in triples:
        row = []
        for right in triples:
            currents = left + tuple(-v for v in right)
            partial_sum = 0
            used = set()
            for i in port_order:
                partial_sum = (partial_sum + currents[i]) % 5
                used.add(partial_sum)
            row.append(5 - len(used))
        matrix.append(row)
    return matrix


def statistics(port_order, total):
    matrix = transfer(port_order, total)
    row_sums = list(map(sum, matrix))
    min_square_entry = min(
        sum(x * y for x, y in zip(row, column))
        for row in matrix for column in zip(*matrix)
    )
    return min(row_sums), max(row_sums), min_square_entry


def main():
    # The right current on wire i is indexed by its label on the next left
    # face. For the second cell R_i leads to L_(i+1 mod 3).
    for name, order, expected in (
        ('A', (0, 3, 1, 4, 2, 5), ((13, 13, 10), (10, 12, 5))),
        ('B', (0, 1, 4, 2, 5, 3), ((8, 8, 3), (9, 17, 5))),
    ):
        for t in range(5):
            result = statistics(order, t)
            assert result == expected[int(bool(t))]
        print(f'{name}, total zero / nonzero: {expected}')


if __name__ == '__main__':
    main()
