"""Small independent checks of the identities in the group-sum argument."""

from itertools import product
from math import log2
from random import Random


def subsets(n):
    return [tuple(i for i in range(n) if mask >> i & 1)
            for mask in range(1, 1 << n)]


def single_row():
    n = 3
    rows = list(product(range(2), repeat=2))
    sets = subsets(n)
    count = 0
    for z in product(range(n), repeat=len(rows)):
        # Scale densities by the number of equally probable rows.
        f = [[n * sum(2*x[j] - 1 for x, v in zip(rows, z) if v == y)
              for y in range(n)] for j in range(2)]
        bound = max(z.count(y) for y in range(n)) * n / len(rows)
        for shifts in sets:
            g = [[sum(f[j][(y+h) % n] for h in shifts)
                  for y in range(n)] for j in range(2)]
            pairs = [(x, (v-h) % n) for x, v in zip(rows, z) for h in shifts]
            information = 0.
            for j in range(2):
                for y in range(n):
                    bits = [x[j] for x, w in pairs if w == y]
                    assert g[j][y] == n * sum(2*b-1 for b in bits)
                    for b in set(bits):
                        p = bits.count(b) / len(bits)
                        information += len(bits) / len(pairs) * p * log2(2*p)
            energy = sum(q*q for row in g for q in row) / (n*len(pairs)**2)
            assert energy / (2*bound) <= information + 1e-12
            assert information <= log2(n / len(shifts)) + 1e-12

        for decoder in product(range(2), repeat=n):
            for totals in sets:
                actual = sum(1-x[decoder[(u-v) % n]]
                             for x, v in zip(rows, z) for u in totals)
                error = 0
                for j in range(2):
                    cell = [s for s, k in enumerate(decoder) if k == j]
                    queried = [x[j] for x, v in zip(rows, z) for u in totals
                               if (u-v) % n in cell]
                    defects = queried.count(0)
                    error += defects
                    lhs = sum(f[j][(u-s) % n] for s in cell for u in totals)
                    assert lhs == n * (len(queried) - 2*defects)
                assert error == actual
                count += 1
    return count


def joint_game():
    rng = Random(1452)
    rows = list(product(range(2), repeat=2))
    count = 0
    for n in (2, 3, 4):
        for _ in range(128):
            labels = [[rng.randrange(n) for _ in rows] for _ in range(3)]
            choices = [[rng.randrange(2) for _ in range(n)] for _ in range(3)]
            wins = [0]*n
            for triple in product(range(len(rows)), repeat=3):
                values = [labels[i][x] for i, x in enumerate(triple)]
                total = sum(values) % n
                indices = [choices[i][sum(values[:i]+values[i+1:]) % n]
                           for i in range(3)]
                wins[total] += all(rows[x][indices[i]] for i, x in enumerate(triple))
            for u in range(n):
                upper = max(labels[2].count(y) for y in range(n))
                for i in range(2):
                    upper *= sum(x[choices[i][(u-v) % n]]
                                 for x, v in zip(rows, labels[i]))
                assert wins[u] <= upper
                count += 1
    return count


def lower_construction():
    for n in range(2, 10):
        counts = [0]*n
        for row in product(range(2), repeat=n):
            if not any(row):
                continue
            for start in range(n):
                index = next((start+k) % n for k in range(n)
                             if row[(start+k) % n])
                counts[index] += 1
        assert counts == [2**n - 1]*n


if __name__ == "__main__":
    print("Single-row decoder and target combinations", single_row())
    print("Three-player bounds by specified total", joint_game())
    lower_construction()
    print("Cyclic label construction checked for sizes 2 through 9")
