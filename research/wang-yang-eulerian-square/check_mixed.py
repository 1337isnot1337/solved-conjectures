"""Exact checks for the Eulerian-square interpolation and initial-minor argument."""

from itertools import combinations
from math import comb, prod


def eulerian(rows, cols):
    table = [[1] * cols for _ in range(rows)]
    for a in range(1, rows):
        for b in range(1, cols):
            table[a][b] = (b + 1) * table[a - 1][b] + (a + 1) * table[a][b - 1]
    return table


def check_initial(table):
    # At order k the columns index the last column of each minor.
    # The first k-1 columns are 0,...,k-2 in all of them.
    count = 0
    previous = [1] * len(table)
    for k in range(1, len(table[0]) + 1):
        pivots = [row[0] for row in table]
        for a, pivot in enumerate(pivots):
            if pivot <= 0:
                raise ArithmeticError(("nonpositive initial minor", a, k))
        count += len(pivots)
        following = []
        for a, (top, bottom) in enumerate(zip(table, table[1:])):
            row = []
            for x, y in zip(top[1:], bottom[1:]):
                value, remainder = divmod(top[0] * y - x * bottom[0], previous[a + 1])
                if remainder:
                    raise ArithmeticError(("inexact condensation", a, k))
                row.append(value)
            following.append(row)
        table, previous = following, pivots
    return count


def numerator(nodes, q):
    # Coefficients of the unnormalized Lagrange polynomial at q.
    p = [1]
    for x in nodes:
        if x != q:
            p = [u - x * v for u, v in zip([0] + p, p + [0])]
    return p


def check_interpolation(table, width, start):
    count = 0
    for size in range(1, width + 1):
        for nodes in combinations(range(1, width + 1), size):
            for i in nodes:
                w = prod(i - x for x in nodes if x != i)
                leading = w * i ** (start + i)
                error = 0
                for q in nodes:
                    p = numerator(nodes, q)
                    actual = sum(c * table[start + j][i - 1] for j, c in enumerate(p))
                    predicted = leading if i == q else 0
                    for h in range(1, i):
                        k = i - h
                        predicted += (-1) ** h * k ** (start + i) * sum(
                            c * k**j * comb(start + i + j + 1, h) for j, c in enumerate(p)
                        )
                    if predicted != actual:
                        raise ArithmeticError(("interpolation", nodes, i, q))
                    error += abs(actual - (leading if i == q else 0))
                if error >= abs(leading):
                    raise ArithmeticError(("row norm", nodes, i))
                count += 1
    return count


if __name__ == "__main__":
    width = 20
    entries = eulerian(12 * width - 1, width)
    print("Barycentrically scaled rows:", check_interpolation(entries, 7, 100), flush=True)
    print("Positive initial minors:", check_initial(entries))
