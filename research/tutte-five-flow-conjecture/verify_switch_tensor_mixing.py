"""Exact checks for the physical pair-collision spectral argument."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm


def words(n, total):
    return [w for w in product(range(1, 5), repeat=n) if sum(w) % 5 == total]


def fibers(states, i, j):
    sampled = {}
    for index, w in enumerate(states):
        key = tuple(v for k, v in enumerate(w) if k != i and k != j)
        sampled.setdefault(key, []).append(index)
    assert all(len(row) in (3, 4) for row in sampled.values())
    return tuple(sampled.values())


def z(k, a):
    return (4 ** k + (4 if a % 5 == 0 else -1) * (-1) ** k) // 5


def one_site_check():
    for n in range(3, 23):
        for s in range(5):
            rows = [[Fraction(z(n - 2, s - a - b), z(n - 1, s - a))
                     for b in range(1, 5)] for a in range(1, 5)]
            assert all(sum(row) == 1 and min(row) >= 0 for row in rows)
            for left, right in combinations(rows, 2):
                variation = sum(abs(x - y) for x, y in zip(left, right)) / 2
                assert variation <= Fraction(5, 4 ** (n - 1) - 1)
            if n <= 5:
                actual = words(n, s)
                assert len(actual) == z(n, s)
                for a, row in enumerate(rows, 1):
                    seen = [w[1] for w in actual if w[0] == a]
                    assert [Fraction(seen.count(b), len(seen)) for b in range(1, 5)] == row


def leading_minors_positive(matrix):
    """Fraction-free symmetric elimination, with Sylvester's criterion."""
    scale = lcm(*(x.denominator for row in matrix for x in row))
    a = [[int(scale * x) for x in row] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                value = a[i][j] * pivot - a[i][k] * a[k][j]
                assert value % previous == 0
                a[i][j] = a[j][i] = value // previous
        previous = pivot


def pair_gap_check(n, s):
    states = words(n, s)
    size = len(states)
    gap = Fraction(10, 9 * n)
    # I - average E - gap(I - average_all) on the mean-zero quotient.
    matrix = [[(1 - gap) * int(i == j) + gap / size for j in range(size)]
              for i in range(size)]
    for i, j in combinations(range(n), 2):
        for row in fibers(states, i, j):
            entry = Fraction(1, comb(n, 2) * len(row))
            for a in row:
                for b in row:
                    matrix[a][b] -= entry
    assert all(sum(row) == 0 for row in matrix)
    # Representatives with last coordinate zero cover all classes modulo constants.
    leading_minors_positive([row[:-1] for row in matrix[:-1]])


def sweep_check(n):
    # Replay all three sweep directions for every boundary pair at once.
    for s in range(5):
        states = words(n, s)
        relations = []
        for i in range(n - 1):
            neighbors = [0] * len(states)
            for group in fibers(states, i, i + 1):
                mask = sum(1 << b for b in group)
                for a in group:
                    neighbors[a] = mask ^ (1 << a)
            relations.append(neighbors)
        full = (1 << len(states)) - 1

        def apply_pass(columns, reverse):
            for neighbors in (reversed(relations) if reverse else relations):
                new = []
                for allowed in neighbors:
                    column = 0
                    while allowed:
                        bit = allowed & -allowed
                        column |= columns[bit.bit_length() - 1]
                        allowed ^= bit
                    new.append(column)
                columns = new
            return columns

        start = [1 << a for a in range(len(states))]
        for first, middle, last in product((False, True), repeat=3):
            pair = apply_pass(apply_pass(start, first), middle)
            if n == 3 and s == 0 and not first and not middle:
                source = states.index((1, 1, 3))
                target = states.index((3, 3, 4))
                assert not (pair[target] & (1 << source))
            assert min(apply_pass(pair, last)) == full


def main():
    one_site_check()
    for n in range(2, 5):
        for s in range(5):
            pair_gap_check(n, s)
    for n in range(2, 7):
        sweep_check(n)
    print("Exact covariance kernels at n=3..22; 15 exact variance forms; "
          "200 full boundary tensors for three monotone path sweeps")


if __name__ == "__main__":
    main()
