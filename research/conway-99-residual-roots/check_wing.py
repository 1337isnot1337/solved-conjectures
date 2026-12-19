"""Check restoration for every two-site deletion in each control edge orbit."""
from itertools import combinations
from pathlib import Path
import sys
from zipfile import ZipFile

import numpy as np

from check import representatives
from reconstruct import check_graph
from recover_wing import restore


def test(A, edge, rng):
    p, q = edge
    o, = np.flatnonzero(A[p] * A[q])
    exterior = np.flatnonzero(A[p]+A[q] == 0)
    wing = exterior[A[o, exterior] == 1]
    assert len(wing) == 20
    mates = 0
    for u, v in combinations(wing, 2):
        mates += A[u, v]
        visible = rng.permutation(np.setdiff1d(exterior, [u, v]))
        result = restore(A[np.ix_(visible, visible)], 22)
        order = [u, v] if np.array_equal(A[u, visible], result[0, 2:]) else [v, u]
        full = order+visible.tolist()
        assert np.array_equal(result, A[np.ix_(full, full)])
    assert mates == 10


def main(path):
    rng = np.random.default_rng(701352)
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
            reps = count = 0
            for edge, size in representatives(A):
                if A[edge]:
                    test(A, edge, rng)
                    reps += 1
                    count += size
            assert count == 2673
            print(Path(name).stem, reps, 190*reps, flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
