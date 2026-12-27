"""Finite checks for eleven.md. Run with python3 -I -B check_eleven.py."""

from collections import Counter
from itertools import combinations
from math import comb


def subsets(points, k):
    return tuple(map(frozenset, combinations(points, k)))


def deletion():
    triples, fours = subsets(range(6), 3), subsets(range(6), 4)
    for h, cap in enumerate([15, 13, 12, 14, 15]):
        cases = 0
        for holes in combinations(triples, h):
            if h == 4 and len(frozenset.intersection(*holes)) != 2:
                continue
            inside = sum(not any(t <= q for t in holes) for q in fours)
            spare = sorted(1 + sum(i in t for t in holes) for i in range(6))
            if h == 4:
                assert inside == 9 and spare == [2, 2, 2, 2, 5, 5]
                core = set(range(6)) - frozenset.intersection(*holes)
                for q in subsets(range(9), 4):
                    old = q & set(range(6))
                    if len(old) == 4 or not q & core or any(t <= q for t in holes):
                        continue
                    # Each core point has at most two crossing triples.
                    if 3 - comb(len(old)-1, 2) <= 2:
                        assert len(q & core) >= 2
                crossings = 4 // 2 + 2 * 2
            else:
                crossings = sum(comb(d, 2) for d in spare) // 3
            assert inside + crossings <= cap
            cases += 1
        assert cases == (comb(20, h) if h < 4 else 15)
        print("holes", h, "cases", cases, "bound", cap)


def links():
    # Add triangles in any order, labelling new vertices at first use.
    # All edges are covered, so every relevant graph has such a labelling.
    pending = [frozenset()]
    seen = set(pending)
    profile = Counter()
    table = [0] * 9
    for graph in pending:
        n = len(frozenset().union(*graph))
        edges = len(graph)
        for k in range(4):
            for old in combinations(range(n), k):
                triangle = old + tuple(range(n, n + 3-k))
                larger = graph.union(subsets(triangle, 2))
                if len(larger) <= 11 and larger not in seen:
                    seen.add(larger)
                    pending.append(larger)
        triangles = sum(all(p in graph for p in subsets(t, 2))
                        for t in combinations(range(n), 3))
        for e in range(edges, 9):
            table[e] = max(table[e], triangles)
        if triangles < 7:
            continue
        degrees = sorted(sum(v in p for p in graph) for v in range(n))
        profile[n, edges, triangles, degrees[0]] += 1
        if n == 5:
            assert edges >= 9 and (edges == 10 or triangles == 7)
        else:
            assert n == 6 and edges == 11 and triangles <= 8
            if triangles == 8:
                # Delete a degree-two vertex to leave nine edges on five
                # points, or take the complement of a four-cycle.
                assert degrees[0] == 2 or degrees == [3, 3, 3, 3, 5, 5]
    assert table == [0, 0, 0, 1, 1, 2, 4, 4, 5]
    print("graphs", len(seen), "dense (order, edges, triangles, minimum degree)", dict(profile))


def counts():
    # The differences decrease by 12 or 18 for each additional block.
    for degree, saving, exceptions in [(8, 8, [9, 10]), (7, 0, [10])]:
        assert [n for n in range(6, 18)
                if degree*n - saving >= 4*(15*(n//6) + comb(n % 6, 4) + 1)] == exceptions
    assert [10 + (8 + 4*comb(n-7, 3))//2 for n in (9, 10)] == [14, 16]
    assert 70 - 4*17 == 2 and comb(4, 3) < 5
    touching = (10*11)//3 - 11 - 7
    singles = 3*(11 - (comb(6, 2) - comb(4, 2)))
    assert 2*touching - singles + 1 == 31 < 33
    assert all(a & b for a in subsets(range(8), 5) for b in subsets(range(8), 5))
    print("single group and ten-point counts verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    deletion()
    links()
    counts()
