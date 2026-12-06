"""Replay both constructive branches of the sparse alternating-palette bound."""
from itertools import combinations
from random import Random


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def extend(span, v):
    return span | {x ^ v for x in span}


def run(m, n, data, rare):
    N = 1 << m
    d = (n - 1).bit_length()
    r = 2 * d + (len(rare) - 1).bit_length()
    T = 1 << ((2 * r + 1) * (d - 1))
    assert rare and m >= ((2 * r + 1) * (d - 1)) + d + 2
    columns = [tuple(data[i][j] for j in range(m)) for i in range(m)]
    values = [(0,) * m]
    for v in range(1, N):
        low = v & -v
        values.append(tuple(a ^ b for a, b in zip(values[v ^ low], columns[low.bit_length()-1])))

    def B(v, w):
        z = 0
        while w:
            low = w & -w
            z ^= values[v][low.bit_length() - 1]
            w ^= low
        return z

    ranks = [rank(row) for row in values]
    low_rank = [v for v in range(N) if ranks[v] <= r]
    vertices = []
    if len(low_rank) > T:
        basis, space = [], {0}
        for _ in range(d):
            first = {}
            for a in low_rank:
                label = tuple(B(u, a) for u in basis)
                b = first.setdefault(label, a)
                if (a ^ b) not in space:
                    v = a ^ b
                    assert ranks[v] <= 2*r
                    assert all(B(u, v) == 0 for u in basis)
                    basis.append(v)
                    space = extend(space, v)
                    break
            else:
                raise AssertionError("extension failed")
        vertices = sorted(space)
        which = "zero on a subspace"
    else:
        for _ in range(n):
            pairs = list(combinations(vertices, 2))
            v = next(v for v in range(N)
                     if all(ranks[v ^ x] > r for x in vertices)
                     and all(B(x ^ y, v ^ x) not in rare for x, y in pairs))
            vertices.append(v)
        which = "avoids the sparse palette"
    assert len(set(vertices)) >= n
    palette = {B(a ^ b, a ^ c) for a,b,c in combinations(vertices, 3)}
    assert palette == {0} if len(low_rank) > T else not palette & rare
    print(f"m={m}, sparse palette size={len(rare)}, low-rank count={len(low_rank)}:"
          f" found {len(vertices)} vertices; {which}")
    return len(low_rank) > T


def matrix(m, values):
    data = [[0]*m for _ in range(m)]
    for (i, j), z in zip(combinations(range(m), 2), values):
        data[i][j] = data[j][i] = z
    return data


if __name__ == "__main__":
    rng = Random(564)
    for m, rare in [(13, {0}), (15, {0, 1}), (15, {1, 2})]:
        p = m*(m-1)//2
        assert run(m, 3, matrix(m, [rng.randrange(2) for _ in range(p)]), rare)
        assert not run(m, 3, matrix(m, [1 << i for i in range(p)]), rare)
        for _ in range(2):
            assert not run(m, 3, matrix(m, [rng.randrange(1 << 11) for _ in range(p)]), rare)
