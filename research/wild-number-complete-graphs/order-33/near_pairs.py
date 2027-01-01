"""Check a boundary example and its two-exchange repair at orders 33 and 34."""

from collections import Counter
from itertools import combinations
from math import factorial
from pathlib import Path
import re

from steiner_redraws import ROOT, stats


def entries(i, j):
    """Three Latin squares of order ten, assembled from four blocks of order five."""
    a, x = divmod(i, 5)
    b, y = divmod(j, 5)
    z = (x + y) % 5
    if (a, b) == (0, 0):
        u = v = z
    elif (a, b) == (0, 1):
        u, v = (z + 1) % 5, (z + 2) % 5
    elif (a, b) == (1, 0):
        # Two further cyclic orders on rows 1,...,4, keeping row 0.
        u = (x % 4 + 1 + y) % 5 if x else z
        v = ((x + 1) % 4 + 1 + y) % 5 if x else z
    else:
        u = int(("01342", "14023", "30214", "42130", "23401")[x][y])
        v = int(("01423", "13204", "42130", "20341", "34012")[x][y])
    return tuple(20 + 5 * (a ^ b) + t for t in (z, u, v))


def factorization():
    mates = [{ROOT: i, i: ROOT} for i in range(33)]

    def edge(c, x, y):
        assert x not in mates[c] and y not in mates[c] and x != y
        mates[c][x], mates[c][y] = y, x

    # Three cyclic systems of order 13 with just the triple 30,31,32 in common.
    labels = set()
    for base in (0, 10, 20):
        ids = dict(zip((0, 1, 4), (30, 31, 32)))
        ordinary = [j for j in range(13) if j not in ids]
        ids.update(zip(ordinary, range(base, base + 10)))
        for seed in ((0, 1, 4), (0, 2, 7)):
            for t in range(13):
                labels.add(tuple(sorted(ids[(i + t) % 13] for i in seed)))
    assert len(labels) == 76
    for p, q, r in sorted(labels):
        edge(p, q, r)
        edge(q, r, p)
        edge(r, p, q)

    for i in range(10):
        for j in range(10):
            z, u, v = entries(i, j)
            edge(z, i, j + 10)
            edge(j + 10, i, u)
            edge(i, j + 10, v)
    return mates


def wins(mates, points):
    # Delete the root. Visit the graph of eleven contracted triples.
    block = [0] * 33
    for i, x in enumerate(points):
        block[x] = i // 3
    for mate in mates:
        seen = {0}
        queue = [0]
        for k in queue:
            for x in points[3*k:3*k+3]:
                y = mate[x]
                if y != ROOT and block[y] not in seen:
                    seen.add(block[y])
                    queue.append(block[y])
        if len(seen) < 11:
            return False
    return True


def swap(points, i, j):
    out = points.copy()
    out[i], out[j] = out[j], out[i]
    return out

def boundary():
    mates = factorization()
    size, multiplicities, squares = stats(mates)
    assert size == 310 and multiplicities == Counter({1: 201, 3: 109})
    assert sum(squares.values()) == 528 and squares[7] == 1
    # Compare each packed partner row against the independently generated matchings.
    source = Path(__file__).resolve().parents[1] / "WildNearPalette.lean"
    rows = re.findall(r"\|\s+(\d+) => (0x[0-9a-f]+)", source.read_text(encoding="utf-8"))
    assert len(rows) == 33
    for c, (name, row) in enumerate(rows):
        assert c == int(name)
        assert int(row, 16) == sum(mates[c][i] << (6*i) for i in range(34))
    print("support, multiplicities, tight pairs", size, dict(multiplicities), squares[7])
    start = [23, 27, 3, 8, 10, 26, 6, 4, 24, 22, 29, 16, 19, 15, 0, 17, 21,
             2, 14, 9, 28, 5, 18, 7, 25, 11, 12, 30, 32, 13, 20, 31, 1]
    assert sorted(start) == list(range(33))
    assert start[3:6] == [8, 10, 26] and mates[8][10] == 26
    assert start[18:21] == [14, 9, 28] and mates[28][14] == 9
    assert not wins(mates, start)
    moves = [(i, j) for i, j in combinations(range(33), 2) if i // 3 != j // 3]
    assert len(moves) == 495
    assert not any(wins(mates, swap(start, i, j)) for i, j in moves)
    end = swap(swap(start, 0, 5), 7, 20)
    assert end == swap(swap(start, 7, 20), 0, 5)
    assert wins(mates, end)
    print("single exchanges rejected, disjoint repairs", len(moves), (23, 26), (4, 28))

    # Make a second start with all four affected triples isolated.
    four = swap(swap(end, 9, 32), 0, 12)
    for b, c in ((0, 27), (3, 1), (4, 15), (10, 20)):
        x, y = set(four[3*b:3*b+3]) - {c}
        assert mates[c][x] == y
    assert not wins(mates, four)
    assert not any(wins(mates, swap(four, i, j)) for i, j in moves)
    assert swap(swap(four, 9, 32), 0, 12) == swap(swap(four, 0, 12), 9, 32) == end
    print("four isolated triples, disjoint repairs", (19, 26), (1, 22))


def arithmetic():
    for k, bound in ((22, 338), (23, 360), (24, 386)):
        values = []
        for z in range(0, 35, 2):
            e = z * (z - 2)
            values.append((z, min(2*k + e, 3*k + e//2, 6*k, 12*z)))
        cutoffs = [max(v - t*z for z, v in values) for t in range(1, 12, 2)]
        assert sum(cutoffs) == bound
        print("neighbours, cutoffs, sum", k, cutoffs, bound)
    for r in range(7):
        for s in range(7):
            cost = (11-r)*max(0, s-3) + (11-s)*max(0, r-3)
            assert 20*r*s <= 12*cost + 30*(r+s)

    cases = {}
    for k in range(22, 34):
        needed = 359 - k*(33-k)
        for l in range(k+1):
            if k*l >= 2*needed and (k-l)*l >= needed:
                cases[k-l, l] = (k-l)*l - needed
    assert cases == {(11, 11): 4, (10, 12): 3, (9, 13): 0, (11, 12): 3,
                     (10, 13): 1, (12, 12): 1, (11, 13): 0}
    print("cut sizes and maximum losses", cases)

    total = factorial(33) // (6**11 * factorial(11))
    assert total == 599606337852121600000
    for m, w, d in ((310, 75124955464023, 170738535146),
                    (309, 4442854924302548, 10097397555234)):
        q = 3213300 - 316*358 - 10000*m
        assert (w-1)*1372810000 < q*total <= w*1372810000
        assert (d-1)*440 < w <= d*440
        print("support bound, margin, wins, starts", m, q, w, d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    arithmetic()
    boundary()
