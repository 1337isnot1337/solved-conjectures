"""Exact examples for the signed resolvent comparison, using SymPy."""

from sympy import Matrix, Rational as Q, eye, kronecker_product as kron, zeros


def psd_rank(matrix):
    """Symmetric elimination over the rationals. Return rank, or fail on a negative direction."""
    assert matrix == matrix.T
    rank = 0
    while matrix.rows:
        col = matrix[1:, :1]
        pivot = matrix[0, 0]
        matrix = matrix[1:, 1:]
        if pivot:
            assert pivot > 0
            matrix -= col * col.T / pivot
            rank += 1
        else:
            assert col.is_zero_matrix
    return rank


def sylvester(matrix, t):
    identity = eye(matrix.rows)
    return (1 - t) * kron(matrix, identity) + t * kron(identity, matrix.T)


def check(matrix, frame):
    n = matrix.rows
    d = n // 2
    assert psd_rank(matrix) == n and psd_rank(matrix[:d, d:]) == d
    assert frame * frame.T == eye(2)
    cells = []
    for i in range(2):
        left = kron(eye(2)[i, :], eye(d))
        for j in range(frame.cols):
            right = kron(frame[:, j], eye(d))
            cell = left * matrix * right
            assert psd_rank(cell) == d
            cells.append((frame[i, j], kron(left, right.T), cell))
    ranks = []
    for t in (0, Q(1, 3), Q(1, 2), 1):
        local = zeros(n**2)
        for weight, project, cell in cells:
            local += weight * project.T * sylvester(cell, t).inv() * project
        gap = sylvester(matrix, t).inv() - local
        ranks.append(psd_rank(gap))
    print(f"block size {d}, {frame.cols} columns, gap ranks {ranks}")


if __name__ == "__main__":
    first = Matrix([[40, 9], [-9, 40]]) / 41
    second = Matrix([[60, -11], [11, 60]]) / 61
    combined = (3 * first).row_join(4 * second) / 5
    a, b, c = Matrix([[6, 1], [1, 5]]), Matrix([[8, 1], [1, 8]]) / 4, Matrix([[5, -1], [-1, 6]])
    assert a * b != b * a and b * c != c * b
    full = a.row_join(b).col_join(b.row_join(c))
    for gamma in (first, combined):
        check(Matrix([[5, 2], [2, 6]]), gamma)
        check(full, gamma)
