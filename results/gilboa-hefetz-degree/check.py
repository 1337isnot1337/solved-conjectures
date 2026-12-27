"""Cross-check the first strict example in the Gilboa–Hefetz comparison.

The proof for all t is independent of this script. Python 3.10 or later.
OpenAI Codex and Cinna Davis, 27 December 2026.
"""
from itertools import combinations, product


def rainbow(a, b, columns):
    """Two rows and four columns, with all eight colors required to differ."""
    for cols in combinations(columns, 4):
        if len({row[j] for row in (a, b) for j in cols}) == 8:
            return True
    return False


def check_bipartite():
    # The sum table on F_3^2. Symmetry handles the second orientation.
    points = list(product(range(3), repeat=2))
    table = [[((x + u) % 3, (y + v) % 3) for u, v in points] for x, y in points]
    if any(len(set(row)) != 9 for row in table):
        raise ValueError("not proper")
    if any(rainbow(a, b, range(9)) for a, b in combinations(table, 2)):
        raise ValueError("rainbow K2,4 in sum table")
    print("K9,9 sum table avoids rainbow K2,4")


def check_complete(second):
    # Vertex 0 sees color j at vertex j, for j from 1 to 9.
    # Vertex 1 has one of the three types from the two-row test.
    n = 10
    table = [[0] * n for _ in range(n)]
    for j in range(1, n):
        table[0][j] = table[j][0] = j
    for j, color in enumerate(second, start=2):
        table[1][j] = table[j][1] = color
    if len(set(second)) != 8 or 1 in second or any(table[1][j] == j for j in range(2, n)):
        raise ValueError("improper initial rows")
    if rainbow(table[0], table[1], range(2, n)):
        raise ValueError("unexpected rainbow in initial pair")

    passed = [0] * (n + 1)
    passed[2] = 1

    def visit(i, j, highest):
        if i == n:
            raise ValueError("avoiding coloring", table)
        if j == n:
            for k in range(i):
                other = [v for v in range(n) if v != i and v != k]
                if rainbow(table[i], table[k], other):
                    return
            passed[i + 1] += 1
            visit(i + 1, i + 2, highest)
            return
        # Each row has at most one color outside the first nine, by
        # the two-row test with vertex 0. A color used for the first
        # time can always be named highest + 1.
        if sum(c > 9 for c in table[i]) > 1:
            return
        limit = 9 if max(table[i]) > 9 else highest + 1
        for c in range(1, limit + 1):
            if c in table[i] or c in table[j]:
                continue
            table[i][j] = table[j][i] = c
            visit(i, j + 1, max(highest, c))
            table[i][j] = table[j][i] = 0

    visit(2, 3, max(second))
    print("row 1", *second, "passing prefixes", *passed[2:])


if __name__ == "__main__":
    check_bipartite()
    check_complete((3, 2, 5, 6, 4, 8, 9, 7))    # cycles of lengths 2, 3 and 3
    check_complete((3, 4, 5, 6, 2, 8, 9, 7))    # cycles of lengths 5 and 3
    check_complete((3, 10, 5, 6, 4, 8, 9, 7))   # path on 2 vertices, two triangles
    print("K10 forces rainbow K2,4")
