"""Recover the graph from 89 signed rows. Input and output are JSON matrices."""
from fractions import Fraction
from itertools import combinations, product
import json
import sys


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def check(rows, n, k):
    """Check every specified entry of A A^T + A = (k - 2) I + 2 J."""
    sets = []
    for i, row in enumerate(rows):
        if len(row) != n or row[i] or set(row) - {0, 1} or sum(row) != k:
            raise ValueError(f"invalid adjacency row {i}")
        s = {j for j, v in enumerate(row) if v}
        for j, t in enumerate(sets):
            if row[j] != rows[j][i] or len(s & t) + row[j] != 2:
                raise ValueError(f"pair {i}, {j} fails")
        sets.append(s)


def normalize(words, n, k, pairing):
    if any(len(w) != n or set(w) - {-1, 0, 1} or w.count(0) != 1 for w in words):
        raise ValueError("expected one zero and n - 1 signs per row")
    labels = [w.index(0) for w in words]
    if len(set(labels)) != len(labels):
        raise ValueError("repeated zero position")
    labels += sorted(set(range(n)) - set(labels))
    signed = [w if dot(w, words[0]) > 0 else [-a for a in w] for w in words]
    if any(dot(u, v) != pairing for u, v in combinations(signed, 2)):
        raise ValueError("incorrect signed dot products")
    signs = [-1 if sum(col) > 0 else 1 for col in zip(*signed)]
    rows = [[int(w[j] * signs[j] > 0) for j in labels] for w in signed]
    check(rows, n, k)
    return rows


def rational_block(rows, k, positive):
    """Solve [B; ones] C = [2J - (H+I)B; y^T] on an orthogonal basis."""
    m = len(rows)
    t = len(rows[0]) - m
    basis = []
    for i in range(m + 1):
        if i == m:
            x = [1] * t
            y = [k - sum(col) for col in zip(*(row[m:] for row in rows))]
        else:
            x = rows[i][m:]
            neighbors = [j for j, a in enumerate(rows[i][:m]) if a]
            y = [2 - a - sum(rows[j][m+h] for j in neighbors) for h, a in enumerate(x)]
        for v, w in basis:
            coef = Fraction(dot(x, v), dot(v, v))
            x = [a - coef*b for a, b in zip(x, v)]
            y = [a - coef*b for a, b in zip(y, w)]
        if any(x):
            basis.append((x, y))
        elif any(y):
            raise ArithmeticError("inconsistent completion")
        if len(basis) == t:
            break

    def entry(i, j):
        return positive*(i == j) + sum(
            Fraction(v[i]*(w[j] - positive*v[j]), dot(v, v)) for v, w in basis
        )

    return [[entry(i, j) for j in range(t)] for i in range(t)]


def complete(rows, n=99, k=14, positive=3):
    """Output order starts at the given rows and may permute unindexed sites."""
    check(rows, n, k)
    while len(rows) < n:
        m = len(rows)
        block = rational_block(rows, k, positive)
        idx = next((i for i, r in enumerate(block) if all(a.denominator == 1 for a in r)), None)
        if idx is None:
            if block[0][0].denominator != n - m:
                raise ArithmeticError("unexpected fractional obstruction")
            z = [1 if (a - block[0][0]).denominator == 1 else -1 for a in block[0]]
            block[0] = [a - Fraction((2*positive+1)*b, n-m) for a, b in zip(block[0], z)]
            if any(a.denominator != 1 for a in block[0]):
                raise ArithmeticError("switch failed")
            idx = 0
        row = [r[m+idx] for r in rows] + list(map(int, block[idx]))
        rows = rows + [row]
        for r in rows:
            r[m], r[m+idx] = r[m+idx], r[m]
        check(rows, n, k)
    check(rows, n, k)
    return rows


def golay():
    # Ternary Golay graph. Follow Davis's conway-99 triangle_ball.py construction.
    points = list(product(range(3), repeat=5))
    for poly in points:
        a = (1, 0, 0, 0, 0)
        steps = set()
        for _ in range(11):
            steps.update((a, tuple(-x % 3 for x in a)))
            a = tuple((x - a[-1]*y) % 3 for x, y in zip((0,) + a[:-1], poly))
        if a == (1, 0, 0, 0, 0) and len(steps) == 22:
            break
    index = {p: i for i, p in enumerate(points)}
    adjacency = [[0]*243 for _ in points]
    for row, p in zip(adjacency, points):
        for step in steps:
            row[index[tuple((a+b) % 3 for a, b in zip(p, step))]] = 1
    check(adjacency, 243, 22)
    return adjacency


def control():
    adjacency = golay()
    words = [[(-1)**(i+j)*(2*a-1+(i == j)) for j, a in enumerate(row)]
             for i, row in enumerate(adjacency[:-10])]
    known = normalize(words, 243, 22, 161)
    assert known == adjacency[:-10]
    assert complete(known, 243, 22, 4) == adjacency
    # Four omitted corners of a rook rectangle force the eigenvalue switch.
    cells = sorted(product(range(3), repeat=2), key=lambda p: 2 not in p)
    rook = [[int((a == c) != (b == d)) for c, d in cells] for a, b in cells]
    check(rook, 9, 4)
    assert rational_block(rook[:5], 4, 1)[0][0] == Fraction(3, 4)
    assert complete(rook[:5], 9, 4, 1) == rook
    print("Reconstructed all 243 Golay vertices from 233 switched signed rows.")
    print("Reconstructed all 9 rook vertices from 5 adjacency rows by eigenvalue switching.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--control"]:
        control()
    else:
        words = json.load(sys.stdin)
        if len(words) != 89 or any(type(x) is not int for row in words for x in row):
            raise ValueError("expected 89 rows of integer signs and zeros")
        print(json.dumps(complete(normalize(words, 99, 14, 49))))
