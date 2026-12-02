"""Replay the three full-size evaluations recorded in zero-place.md at U = 8."""


def augmented_determinant(h, k, value):
    indices = range(k, k + h)
    precision = 3 * (h + k + 3) ** 2 + 100
    modulus = 1 << precision
    inverses = [0] + [pow(8**v - 1, -1, modulus) for v in range(1, h + k)]
    partial = [0]
    for inverse in inverses[1:]:
        partial.append((partial[-1] + inverse) % modulus)

    def entry(i, j):
        result = (value - partial[i] - partial[j]) << (3 * i * j)
        for v in range(1, i + 1):
            # Sum U^(ij-vu) for u = 1,...,j by the geometric formula.
            result += ((8**(v * j) - 1) * inverses[v]) << (3 * (i - v) * j)
        return result % modulus

    matrix = [[entry(i, j) for j in indices] for i in indices]
    order, unit = 0, 1
    for col in range(h):
        candidates = ((x & -x, i, j) for i in range(col, h) for j in range(col, h)
                      if (x := matrix[i][j]))
        power, i, j = min(candidates)
        valuation = power.bit_length() - 1
        assert valuation + 3 <= precision
        order += valuation
        if i != col:
            matrix[i], matrix[col] = matrix[col], matrix[i]
            unit = -unit
        if j != col:
            for row in matrix:
                row[j], row[col] = row[col], row[j]
            unit = -unit
        pivot_unit = matrix[col][col] // power
        unit = (unit * pivot_unit) % 8
        reduced_modulus = modulus // power
        inverse = pow(pivot_unit, -1, reduced_modulus)
        # Every active entry is divisible by power, so the choice of lift of
        # the row multiplier modulo reduced_modulus does not change the update.
        for i in range(col + 1, h):
            multiplier = matrix[i][col] // power * inverse % reduced_modulus
            for j in range(col + 1, h):
                matrix[i][j] = (matrix[i][j] - multiplier * matrix[col][j]) % modulus

    vandermonde_order = sum((h - i - 1) * (k + i) for i in range(h))
    pole, remainder = divmod(3 * (k * sum(indices) + vandermonde_order) - order, 3)
    assert remainder == 0
    return pole, unit


if __name__ == '__main__':
    for h, k, value, expected in [(60, 3, 0, (15953, 7)), (60, 3, 5, (15953, 7)),
                                  (120, 6, 2, (127684, 1))]:
        actual = augmented_determinant(h, k, value)
        assert actual == expected, (h, k, value, actual)
        print(f'h={h}, k={k}, X={value}: pole={actual[0]}, odd part mod 8={actual[1]}')
