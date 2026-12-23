"""Exact checks for mean-overlap.md. Python 3, no third-party packages."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, comb
from typing import NamedTuple


class Row(NamedTuple):
    outdegree: int
    indegree: int
    second: int
    triangles: int
    size_sum: int
    overlap: int


def measure(out):
    vertices = set(range(len(out)))
    incoming = [set() for _ in out]
    for v, row in enumerate(out):
        assert row <= vertices and v not in row
        for u in row:
            assert v not in out[u]
            incoming[u].add(v)
    closed = [row | {v} for v, row in enumerate(out)]
    rows = []
    for v, row in enumerate(out):
        size_sum = sum(len(closed[u]) for u in row)
        overlap = sum(len(closed[u] & closed[w]) for u, w in combinations(row, 2))
        # Compare pair intersections with a histogram of closed-set memberships.
        freq = Counter(y for u in row for y in closed[u])
        assert overlap == sum(comb(t, 2) for t in freq.values())
        second = {y for u in row for y in out[u]} - row - {v}
        assert set(freq) == second | row
        triangles = sum(len(out[u] & incoming[v]) for u in row)
        rows.append(Row(len(row), len(incoming[v]), len(second), triangles,
                        size_sum, overlap))
    return rows


def check_bounds(rows, k):
    n = len(rows)
    e = sum(r.outdegree for r in rows)
    d = min(r.outdegree for r in rows)
    b = min(r.indegree for r in rows)
    M = sum(r.indegree * (1+r.outdegree) for r in rows)
    P = sum(r.overlap for r in rows)
    D = comb(k+1, 2)
    R = k*M - P - 2*D*e
    assert M == sum(r.size_sum for r in rows)
    for r in rows:
        score = k*r.size_sum - r.overlap
        assert score <= D*(r.outdegree+r.second)
        assert score <= D*(n-1-r.indegree) + k*r.triangles
    triangles, rem = divmod(sum(r.triangles for r in rows), 3)
    assert rem == 0
    surplus = sum(r.second-r.indegree for r in rows)
    witnesses = sum(r.second >= r.indegree for r in rows)
    assert D*surplus >= R
    assert 3*k*triangles >= R + D*(3*e-n*(n-1))
    assert (n-d-b)*witnesses >= n + ceil(Fraction(R, D))
    if P <= e*(d*d//4):
        assert surplus >= 0 and witnesses > 0
        if n <= 3*d:
            assert 6*triangles >= n*((d+1)//2 + 1)
    return e, M, P, R


def check_table():
    for c, ks, expected, cauchy in (
        (5, (5, 5, 6), (852, 851, 850), (849, 850, 850)),
        (36, (36, 36, 37), (77, 76, 75), (77, 76, 75)),
    ):
        for m, k, target, basic in zip((73, 74, 75), ks, expected, cauchy):
            assert ceil(Fraction(k*m*74-c*comb(m, 2), comb(k+1, 2)))-m == target
            assert ceil(Fraction(m*74**2, 74+(m-1)*c))-m == basic
        print("Mean cap", c, "gives", expected)


def circulant():
    return [{(v + (j if j % 3 else -j)) % 219 for j in range(1, 74)}
            for v in range(219)]


def check_examples():
    out = circulant()
    for v in (74, 75):
        out[v].remove(76)
        out[v].add(v+74)
    rows = measure(out)
    assert all(r.outdegree == 73 for r in rows)
    assert min(r.indegree for r in rows) == rows[76].indegree == 71
    r = rows[0]
    assert r.indegree == 73 and r.overlap == 85848
    assert Fraction(r.overlap, comb(73, 2)) == Fraction(98, 3)
    assert 1 in out[0] and 3 in out[1] and 0 in out[3]
    assert 34*r.size_sum - r.overlap - comb(35, 2)*145 == 11545
    assert ceil(Fraction(11545, 34)) == 340 <= r.triangles == 1801
    check_bounds(rows, 37)
    print("Order 219, triangles through 0", r.triangles)

    out = circulant()
    B = out[0].copy()
    x, y = 219, 220
    Z = set(range(221, 294))
    for v, row in enumerate(out):
        row.update({x, y} if v else {x})
    out.extend([Z, Z] + [B for _ in Z])
    rows = measure(out)
    assert {r.outdegree for r in rows} == {73, 74, 75}
    assert min(r.indegree for r in rows) == 2
    assert [v for v, r in enumerate(rows) if r.second < r.indegree] == [x, y]
    for v in (x, y):
        assert rows[v].overlap == 73*comb(73, 2)
        assert rows[v].second == 73 and rows[v].indegree == 219-(v == y)
    e, M, P, R = check_bounds(rows, 33)
    pairs = sum(comb(r.outdegree, 2) for r in rows)
    assert (e, M, P, pairs) == (21899, 1663085, 27028542, 804751)
    assert P < 36*pairs
    assert ceil(Fraction(R, comb(34, 2))) == 5852
    assert ceil(Fraction(294+5852, 294-73-2)) == 29
    print("Order 294, Sullivan witnesses", sum(r.second >= r.indegree for r in rows))


def orientations(out):
    # Assign the next row, excluding loops and reversals of earlier arcs.
    v = len(out)
    if v == 6:
        yield out
        return
    candidates = [u for u in range(6) if u > v or (u < v and v not in out[u])]
    for pair in combinations(candidates, 2):
        yield from orientations(out + [set(pair)])


def check_small():
    total = global_cases = local_cases = 0
    for out in orientations([]):
        rows = measure(out)
        total += 1
        _, _, P, _ = check_bounds(rows, 1)
        check_bounds(rows, 2)
        global_cases += P <= 9  # Six pairs with mean at most 3/2.
        for r in rows:
            if r.indegree >= 2 and 2*r.overlap <= 3:
                local_cases += 1
                assert r.triangles >= 1
    assert (total, global_cases, local_cases) == (14490, 8220, 29520)
    print(total, "orientations,", global_cases, "global cases,", local_cases, "local cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_table()
    check_examples()
    check_small()
