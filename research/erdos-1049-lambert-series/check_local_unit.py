"""Compare the determinant of the moment matrix to its predicted p-adic leading unit."""

from itertools import permutations
from math import prod


def determinant(matrix, modulus):
    size = len(matrix)
    total = 0
    for columns in permutations(range(size)):
        inversions = sum(columns[i] > columns[j] for i in range(size)
                         for j in range(i + 1, size))
        total += (-1) ** inversions * prod(matrix[i][j] for i, j in enumerate(columns))
    return total % modulus


def check(p, r, a, sign, h, k):
    pole_sum = sum(range(k, k + h))
    exponent = k * pole_sum + h * pole_sum + sum(
        i * (k + 1 + 2 * (h - i)) for i in range(1, h + 1))
    precision = r * exponent + 1
    modulus = p ** precision
    z = (sign * p ** r * pow(a, -1, modulus)) % modulus
    moments = [0] * (2 * h - 1)
    # Node v enters every moment with valuation at least r*(k+1)*v.
    for v in range(1, (precision - 1) // (r * (k + 1)) + 1):
        node = pow(z, v, modulus)
        factors = prod((1 - pow(z, j + v, modulus)) % modulus for j in range(k, k + h))
        weight = pow(z, pole_sum + (k + 1) * v, modulus) * pow(factors, -1, modulus)
        for i in range(len(moments)):
            moments[i] = (moments[i] + weight) % modulus
            weight = weight * node % modulus
    matrix = [[moments[i + j] for j in range(h)] for i in range(h)]
    actual = pow(z, k * pole_sum, modulus) * determinant(matrix, modulus) % modulus
    assert actual == pow(z, exponent, modulus), (p, r, a, sign, h, k)


if __name__ == "__main__":
    count = 0
    for p, r, a in [(2, 1, 3), (2, 2, 7), (3, 1, 5), (5, 1, 9)]:
        for sign in [-1, 1]:
            for h in range(1, 5):
                for k in range(4):
                    check(p, r, a, sign, h, k)
                    count += 1
    print(f"Leading term verified from the moment matrices in {count} cases.")
