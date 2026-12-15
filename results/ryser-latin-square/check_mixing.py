"""Finite checks for the three-column walk. No numerical spectral estimates."""

from collections import Counter
from itertools import permutations, product


def require(condition):
    if not condition:
        raise ArithmeticError("failed identity")


def check(square):
    n = len(square)
    labels = range(n)
    require(all(sorted(line) == list(labels) for line in [*square, *zip(*square)]))
    inv = [[row.index(s) for s in labels] for row in zip(*square)]
    matrix = [[0] * n for _ in labels]
    triples = [Counter() for _ in range(6)]

    def step(x, i, j, k):
        u = square[x][i]
        r = inv[k][u]
        v = square[r][j]
        s = inv[i][v]
        w = square[s][k]
        y = inv[j][w]
        return y, (r, s, i, j, k, u, v, w), (
            (x, i, u), (r, j, v), (s, k, w),
            (y, j, w), (r, k, u), (s, i, v))

    for x in labels:
        counts = [Counter() for _ in range(8)]
        for i, j, k in product(labels, repeat=3):
            y, aux, cells = step(x, i, j, k)
            matrix[x][y] += 1
            for a, h in zip(counts, aux):
                a[h] += 1
            for c, (r, col, sym) in zip(triples, cells):
                require(square[r][col] == sym)
                c[r, col] += 1
            z, _, rev = step(y, j, i, k)
            require(z == x and Counter(cells[:3]) == Counter(rev[3:]))
            require(Counter(cells[3:]) == Counter(rev[:3]))
            if len({i, j, k}) == 3:
                for half in (cells[:3], cells[3:]):
                    require(all(len(set(part)) == 3 for part in zip(*half)))
                require(set(aux[:2]).isdisjoint([x, y]))
            # One Eberhard--Manners--Mrazovic step on (r,i), choosing j.
            r = inv[k][square[x][i]]
            new_row = inv[i][square[r][j]]
            require(inv[i][square[r][k]] == x)
            require(inv[j][square[new_row][k]] == y)
        require(all(len(c) == n and set(c.values()) == {n**2} for c in counts))
    require(all(len(c) == n**2 and set(c.values()) == {n**2} for c in triples))
    require(all(matrix[i][j] == matrix[j][i] for i, j in permutations(labels, 2)))
    return matrix


if __name__ == "__main__":
    cyclic = [[(x+y) % 7 for y in range(7)] for x in range(7)]
    fano = [[((x ^ y) or x)-1 for y in range(1, 8)] for x in range(1, 8)]
    # The noncommutative table of permutations on three letters.
    perms = list(permutations(range(3)))
    nonabelian = [[perms.index(tuple(p[q[i]] for i in range(3)))
                   for q in perms] for p in perms]
    for name, square in [("cyclic", cyclic), ("Fano", fano), ("S3", nonabelian)]:
        counts = check(square)
        if name == "cyclic":
            require(all(counts[i][i] == 343 for i in range(7)))
        if name == "Fano":
            require(all(counts[i][j] == (223 if i == j else 20)
                        for i in range(7) for j in range(7)))
        print(f"{name}: {len(square)**4} choices, first row {counts[0]}")
