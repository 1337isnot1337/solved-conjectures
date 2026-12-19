"""Replay the Eulerian prefix obstruction from issue 804 with integer arithmetic."""

from collections import defaultdict
from itertools import permutations
from math import prod


def prefix_rows():
    counts = {(0, 0): 1}
    endpoints = ((0, 1), (0, 2), (1, 2), (2, 2))
    for length in range(1, 9):
        following = defaultdict(int)
        for (u, v), count in counts.items():
            for x in (u, u + 1):
                for y in (v, v + 1):
                    if x <= y:
                        following[x, y] += (v - u + 1) * count
        counts = following
        if length >= 5:
            yield tuple(counts[p] for p in endpoints)


def determinant(rows):
    n = len(rows)
    result = 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for j in range(n) for i in range(j))
        result += (-1) ** inversions * prod(rows[i][j] for i, j in enumerate(perm))
    return result


if __name__ == "__main__":
    rows = tuple(prefix_rows())
    assert rows == (
        (31, 180, 416, 302),
        (63, 602, 1491, 1191),
        (127, 1932, 5034, 4293),
        (255, 6050, 16365, 14608),
    )
    assert determinant(rows) == -46936
    print("Prefix determinant", determinant(rows))
