"""Verify signed-support cuts by deleting one vertex or the endpoints of an edge."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

from exchanges import isomorphisms


def check_mass():
    # x and y have squared norms m+2u and m+2v. Reverse signs for u <= v.
    possible = []
    for m in range(1, 15):
        for u in range((14-m)//2 + 1):
            v = 14-m-u
            if m < 8 and v:
                continue  # An entry >= 2 requires at least 8 opposite mass.
            # A positive entry j reduces the support by j-1 <= binom(j, 2).
            sites = 2*m-u-v
            bound = 2*m*m - 30*m + 142 - 20*(v-u) - 2*sites
            if bound < 0:
                continue
            if m <= 10:
                assert v >= 2 and 16-m > 4  # Two doubles cannot fit.
                continue
            possible.append((m, u, v, bound//10))
    assert possible == [(12, 1, 1, 2), (13, 0, 1, 2), (14, 0, 0, 5)]
    assert 2*11 + 2*2 > 5*5  # The one-double equality obstruction.


def delete(g, gone):
    keep = [i for i in range(len(g)) if i not in gone]
    return tuple(sum(((g[i] >> j) & 1) << k for k, j in enumerate(keep)) for i in keep)


def derive(graphs):
    roots, rows = {}, {}
    for i, g in enumerate(graphs):
        n = len(g)
        if n < 9:
            continue
        deg = [x.bit_count() for x in g]
        edges = sum(deg)//2
        if n == 9 and edges == 16:
            assert max(deg) == 4
            u = sum(comb(4-d, 2) for d in deg)
            assert u in (0, 1)
            roots[i] = (g, 4-u)
            rows[i] = Counter({i: 5})
            continue
        if n == 10 and edges >= 19:
            terms = [((j,), comb(max(d-1, 0), 2)) for j, d in enumerate(deg)]
        elif n == 11 and edges >= 21:
            terms = [((j, k), max(deg[j]-2, 0)*max(deg[k]-2, 0))
                     for j, k in combinations(range(n), 2) if g[j] >> k & 1]
        else:
            continue
        for gone, weight in terms:
            if not weight or edges-sum(deg[j] for j in gone)+len(gone)-1 != 16:
                continue
            h = delete(g, gone)
            r, = [r for r, (b, _) in roots.items() if isomorphisms(h, b)]
            rows[r][i] -= (roots[r][1] if n == 10 else 1)*weight
    assert i == 512600 and len(rows) == 12
    return rows


def cuts():
    rows = {}
    for row in Path(__file__).with_suffix(".cuts").read_text().splitlines():
        items = list(map(int, row.split()))
        d = dict(zip(items[::2], items[1::2], strict=True))
        assert len(d)*2 == len(items) and d[items[0]] == 5
        assert items[0] not in rows
        rows[items[0]] = d
    assert len(rows) == 12
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--generator", type=Path, help="pinned Davis catalogue generator")
    parser.add_argument("vectors", type=Path, nargs="*", help="unlabelled counts, one per line")
    args = parser.parse_args()
    check_mass()
    saved = cuts()
    print("mass cases checked, loaded", len(saved), "rows in root order", *saved)
    if args.generator:
        assert sha256(args.generator.read_bytes()).hexdigest() == (
            "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d")
        catalogue, _, _, _ = run_path(str(args.generator))["build"](11)
        assert derive(catalogue) == saved
        print("all rows reproduced by deletion")
    for path in args.vectors:
        data = path.read_bytes()
        x = list(map(int, data.split()))
        assert len(x) == 512601 and min(x) >= 0
        print(sha256(data).hexdigest(), *(sum(w*x[i] for i, w in row.items())
                                         for row in saved.values()))
