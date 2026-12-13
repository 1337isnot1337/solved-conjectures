"""Check common-row equations on the eight 243-point control graphs.

Invoke with Djematene's supplement ZIP as argument. Requires NumPy. Matrix
products below are int64. No floating-point rank is used.
"""

from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys
from zipfile import ZipFile

import numpy as np


DIGEST = "4e22ba9c83d8f7741ec77e1d3899659e71c85f90a8a41ceb6e34df841b766105"
P = 1_000_003


def exact_rank(f):
    """Lower bound from a modular minor, upper bound from integral relations."""
    n = f.shape[1]
    gram = f.T @ f
    pivots = []
    for i in range(n):
        j = len(pivots)
        candidates = np.flatnonzero(gram[j:, i])
        if not candidates.size:
            continue
        k = j + candidates[0]
        gram[[j, k]] = gram[[k, j]]
        row = gram[j] * pow(int(gram[j, i]), -1, P) % P
        targets = np.flatnonzero(gram[:, i])
        gram[targets] = (gram[targets] - gram[targets, i, None] * row) % P
        gram[j] = row
        pivots.append(i)
    for i in sorted(set(range(n)) - set(pivots)):
        x = np.zeros(n, np.int64)
        x[i] = 1
        x[pivots] = -gram[:len(pivots), i]
        # Independent over Q by the diagonal block on the nonpivot positions.
        for scale in range(1, 50):
            y = (scale * x + P // 2) % P - P // 2
            if not (f @ y).any():
                break
        else:
            raise AssertionError("inconclusive rank bound")
    return len(pivots)


def audit(data):
    a = np.zeros((243, 243), np.int64)
    for line in data.splitlines():
        i, j = map(int, line.split())
        assert 0 <= i < j < 243 and not a[i, j]
        a[i, j] = a[j, i] = 1
    assert np.all(a @ a + a == 20 * np.eye(243, dtype=np.int64) + 2)
    anchors = np.flatnonzero(a[0])
    outer = a[0] == 0
    outer[0] = False
    axes = [(i, j) for i, j in combinations(anchors, 2) if a[i, j]]
    assert len(axes) == 11

    ranks = Counter()
    for i, j in combinations(axes, 2):
        x = a[i[0]] + a[i[1]]
        y = a[j[0]] + a[j[1]]
        w, u, c = [np.flatnonzero(outer & (x + y == t)) for t in range(3)]
        l = np.array([v for v in anchors if v not in i + j])
        assert (len(w), len(u), len(c), len(l)) == (144, 72, 4, 18)

        z = a[np.ix_(w, w)]
        f = a[np.ix_(w, u)]
        g = a[np.ix_(w, l)]
        m = a[np.ix_(u, l)]
        h = a[np.ix_(u, u)]
        corner = a[np.ix_(c, u)]
        assert not (f @ (x[u] - y[u])).any()
        assert np.all(f.sum(0) == 14 + corner.sum(0))
        assert np.all(f.sum(1) == 8 - 2 * a[np.ix_(c, w)].sum(0))
        assert np.all(f @ m + g + z @ g + g @ a[np.ix_(l, l)] == 2)
        assert np.all(f @ h + g @ m.T + f + z @ f + a[np.ix_(w, c)] @ corner == 2)
        ranks[exact_rank(f)] += 1
    return ranks


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Pass the supplement ZIP and enable assertions.")
    archive = Path(sys.argv[1])
    assert sha256(archive.read_bytes()).hexdigest() == DIGEST
    assert all(P % j for j in range(2, isqrt(P) + 1))
    total = Counter()
    with ZipFile(archive) as z:
        for name in z.namelist():
            if name.endswith(".edges"):
                ranks = audit(z.read(name))
                print(name, ranks)
                total.update(ranks)
    assert total == {70: 110, 71: 330}
