"""Exact local inequalities and recovery tests. Optional argument: the 243-graph ZIP."""

import sys
from itertools import product
from math import comb
from zipfile import ZipFile

from rows import completions, forced_rows


def check_bounds():
    # Test the pointwise bound for every possible site type and both memberships.
    for u, w in ((0, 0), (0, 1), (1, 0)):
        for r, q in product(range(3 - u), range(15)):
            value = (u + w + r + 2*q + u*q - w*r
                     - q*(q-1) - w*q - 3*(q*r + u*q))
            assert value <= 2 * int(bool(u or w or r != q))
    for k in (2, 3, 4):
        assert 45*k - 8*k*k >= 52
    # Independent interpolation at five values checks the degree-four expansion.
    for x in range(-1, 4):
        r = 6 + x
        z = 3*r - 13
        value = 4*(z*(75 + r*r) + 26*(12*r - 10) - 1011 - r**4) + 19*z*z
        assert value == -4*x**4 - 84*x**3 - 529*x*x - 66*x - 85
    assert 66**2 < 4*445*85
    assert [n*(n-1)//81 for n in (25, 26)] == [7, 8]
    # The outer pointwise estimates and the equality cases used in NEXT.md.
    for r, z in product(range(3), range(2)):
        for q in range(6-z):
            lhs = 6*int(bool(z or r != q))
            common = 4*q-q*(q-1)-z*q
            first = -r+8*(r == 2)+common-3*q*r+z*(2*(r == 0)+7*(r == 1))
            second = 6*r-6*(r == 2)+common-10*q*r+2*z*(r == 0)
            assert lhs >= max(first, second)
            if r == 1 and not z and q != 1:
                assert lhs-first >= 7
    for t in range(1, 26):
        assert (30-2*t)*(99-t)+64*t == 2*(27-t)*(55-t) > 0
    print("Local and fiber inequalities, fourth moment polynomial and degree bounds checked.")


def graph_lines(neighbors):
    return ["".join("1" if j in s else "0" for j in range(len(neighbors)))
            for s in neighbors]


def masked(lines, sites):
    return [None if i in sites else r for i, r in enumerate(lines)]


def check_chain(lines, sites, k):
    rows = [int(line[::-1], 2) for line in lines]
    assert forced_rows(masked(rows, sites), k) == rows


def test_transpositions(neighbors):
    k = len(neighbors[0])
    lines = graph_lines(neighbors)
    for b in (min(neighbors[0]), min(set(range(1, len(lines))) - neighbors[0])):
        p = list(range(len(lines)))
        p[0], p[b] = b, 0
        other = ["".join(lines[i][j] for j in p) for i in p]
        sites = {i for i, (r, t) in enumerate(zip(lines, other)) if r != t}
        assert len(sites) == 2*k - 2
        found = list(completions(masked(lines, sites), k))
        assert lines in found and other in found
        assert len(found) == (4 if k == 4 else 2)
        rows = [int(line[::-1], 2) for line in lines]
        assert forced_rows(masked(rows, sites), k) is None


def check_rook():
    neighbors = [{j for j in range(9) if i != j and (i//3 == j//3 or i%3 == j%3)}
                 for i in range(9)]
    test_transpositions(neighbors)
    lines = graph_lines(neighbors)
    for mask in range(1 << 9):
        sites = {i for i in range(9) if mask >> i & 1}
        if len(sites) <= 5:
            assert list(completions(masked(lines, sites), 4)) == [lines]
            check_chain(lines, sites, 4)
    # Two inconsistent known rows of the correct weight.
    assert not list(completions(["011110000", "001111000"] + [None]*7, 4))
    assert not list(completions(["0"*99]*73 + [None]*26))
    print("Rook checks passed for both swap types and", sum(comb(9, i) for i in range(6)),
          "sets with at most five missing rows.")


def check_archive(path):
    with ZipFile(path) as archive:
        graphs = [s for s in archive.namelist()
                  if "/srg243_eight/supplement/graphs/" in s and s.endswith(".edges")]
        assert len(graphs) == 8
        for name in graphs:
            neighbors = [set() for _ in range(243)]
            for line in archive.read(name).splitlines():
                i, j = map(int, line.split())
                neighbors[i].add(j)
                neighbors[j].add(i)
            test_transpositions(neighbors)
            check_chain(graph_lines(neighbors), range(25), 22)
    print("All eight 243-vertex controls passed both transpositions and forced recovery of 25 rows.")


if __name__ == "__main__":
    check_bounds()
    check_rook()
    if len(sys.argv) > 1:
        check_archive(sys.argv[1])
