"""Check the pole and its starting coefficient via an independent augmented determinant."""

from math import prod


def determinant(matrix):
    """Fraction-free elimination over the integers, including singular inputs."""
    previous = sign = 1
    for col in range(len(matrix) - 1):
        pivot_row = next((i for i in range(col, len(matrix)) if matrix[i][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
            sign = -sign
        pivot = matrix[col][col]
        for row in range(col + 1, len(matrix)):
            for j in range(col + 1, len(matrix)):
                numerator = pivot * matrix[row][j] - matrix[row][col] * matrix[col][j]
                matrix[row][j], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = pivot
    return sign * matrix[-1][-1]


def check(h, k, base=16):
    indices = range(k, k + h)
    common = prod(base**v - 1 for v in range(1, k + h))
    partial = [0]
    for v in range(1, k + h):
        partial.append(partial[-1] + common // (base**v - 1))
    # det(C) differs from the normalized Q by U^G times a signed Vandermonde.
    # After extracting its leading power the latter has leading coefficient +/-1.
    def cost(j, r):
        return (k + 1 + 2 * (h - r - 1)) * j - sum(min(j, v) for v in indices)

    delta_order = 0
    for r in range(h):
        lower = r if r < k else k + (r - k) // 2
        delta_order += min(cost(j, r) for j in range(lower, k + h + 1))
    order = delta_order + sum((h - i - 1) * (k + i) for i in range(h))
    assert order >= 0

    signs = {1, -1}
    for value in [-2, -1, 0, 1, 2, 3]:
        matrix = [[base**(i*j) * (common * value - partial[i] - partial[j])
                   + common * sum(base**(i*j-u*v) for u in range(1, i+1)
                                  for v in range(1, j+1))
                   for j in indices] for i in indices]
        leading, remainder = divmod(determinant(matrix), base**order)
        assert remainder == 0, (h, k, value)
        shape = max(h - k, 0) % 3
        expected = [1, value, value**2 + value + 1][shape]
        signs = {s for s in signs if (leading - s * common**h * expected) % base == 0}
    assert signs, (h, k)


if __name__ == '__main__':
    count = 0
    for h in range(1, 10):
        for k in range(h + 3):
            check(h, k)
            count += 1
    print(f"Checked {count} shapes at six integer specializations each.")
