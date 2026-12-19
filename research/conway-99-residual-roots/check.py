"""Check pair reconstruction on the eight Djematene archive controls."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from zipfile import ZipFile

import numpy as np
import pynauty

from reconstruct import check_graph, reconstruct


def representatives(A):
    # Only use permutations independently tested on the full adjacency matrix.
    adj = {i: np.flatnonzero(row).tolist() for i, row in enumerate(A)}
    graph = pynauty.Graph(len(A), adjacency_dict=adj)
    generators = pynauty.autgrp(graph)[0]
    for g in generators:
        assert sorted(g) == list(range(len(A))) and np.array_equal(A, A[np.ix_(g, g)])
    unseen = {(i, j) for i, j in combinations(range(len(A)), 2)}
    assert len(unseen) == 29403
    while unseen:
        pair = min(unseen)
        unseen.remove(pair)
        todo = [pair]
        count = 0
        while todo:
            i, j = todo.pop()
            count += 1
            for g in generators:
                entry = tuple(sorted((g[i], g[j])))
                if entry in unseen:
                    unseen.remove(entry)
                    todo.append(entry)
        yield pair, count


def test(A, pair, rng):
    # Strip every hidden label, then relabel the visible vertices.
    x, y = pair
    boundary = np.setdiff1d(np.flatnonzero(A[x] + A[y]), pair)
    start = len(boundary) + 2
    exterior = rng.permutation(np.setdiff1d(np.arange(len(A)), [*pair, *boundary]))
    F = A[np.ix_(exterior, exterior)]
    B = reconstruct(F, 22)
    # Compare every entry under the forced identification of the hidden rows.
    lookup = {tuple(A[i, exterior]): i for i in boundary}
    assert len(lookup) == start-2
    order = [lookup[tuple(row)] for row in B[2:start, start:]]
    roots = [x, y] if A[x, order[2]] == B[0, 4] else [y, x]
    full = roots + order + exterior.tolist()
    assert sorted(full) == list(range(243)) and np.array_equal(A[np.ix_(full, full)], B)
    return "edge" if A[x, y] else "nonedge"


def main(path):
    if not __debug__:
        raise SystemExit("run without -O")
    rng = np.random.default_rng(261016266)
    with ZipFile(path) as z:
        files = sorted(n for n in z.namelist() if '/srg243_eight/supplement/graphs/' in n
                       and n.endswith('.edges'))
        assert len(files) == 8
        for name in files:
            A = np.zeros((243, 243), dtype=np.int64)
            for line in z.read(name).splitlines():
                i, j = map(int, line.split())
                A[i, j] = A[j, i] = 1
            check_graph(A, 22)
            counts = Counter()
            reps = Counter()
            for pair, size in representatives(A):
                kind = test(A, pair, rng)
                counts[kind] += size
                reps[kind] += 1
            assert counts == {"edge": 2673, "nonedge": 26730}
            print(Path(name).stem, reps["edge"], reps["nonedge"], flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
