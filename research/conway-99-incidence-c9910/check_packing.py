"""Exercise the packing identity on the rook graph and optional 243-site controls."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import combinations
from pathlib import Path
import sys
from zipfile import ZipFile

import numpy as np


def incidence(A, n, degree):
    assert A.shape == (n, n) and np.isin(A, [0, 1]).all()
    assert np.array_equal(A, A.T) and not A.diagonal().any()
    assert (A.sum(axis=1) == degree).all()
    C = A.astype(np.int64)
    assert np.array_equal(C @ C + C, (degree - 2) * np.eye(n, dtype=np.int64) + 2)
    lines = []
    for i, j in zip(*np.triu(A, k=1).nonzero()):
        (k,) = np.flatnonzero(A[i] & A[j])
        if k > j:
            lines.append((i, j, k))
    L = np.array(lines)
    B = np.zeros((len(L), n), dtype=np.int16)
    for i, line in enumerate(L):
        B[i, line] = 1
    assert np.array_equal(B.T @ B, C + (degree // 2) * np.eye(n))
    return L, B @ A @ B.T


def check(A, L, contacts, selected):
    owner = np.full(len(A), -1)
    for i, line in enumerate(selected):
        assert (owner[L[line]] == -1).all()
        owner[L[line]] = i
    D = contacts[np.ix_(selected, selected)]
    a, b, c = (int(np.count_nonzero(D == j) // 2) for j in (1, 2, 3))
    n, N = Counter(), Counter()
    for row in np.delete(owner[L], selected, axis=0):
        hits = row[row >= 0]
        n[len(hits)] += 1
        if len(hits) < 2:
            continue
        pairs = [D[i, j] for i, j in combinations(hits, 2)]
        q = pairs.count(3)
        N[q] += 1
        if q == 2:
            assert min(pairs) == 1
    F = (D == 3).astype(int)
    h = int((F @ F * F).sum() // 6)
    assert n[2] + 3 * n[3] == a + 2 * b + 3 * c
    assert N[3] == 3 * h and sum(i * count for i, count in N.items()) == 3 * c
    assert 2 * (a + b - n[3] + 3 * h) == a - N[2] + N[0]
    uncovered = np.flatnonzero(owner == -1)
    edges = A[np.ix_(uncovered, uncovered)].sum() // 2
    assert n[3] == len(L) - len(selected) - A[0].sum() // 2 * len(uncovered) + edges - n[0]
    extra = 0
    for i, j in zip(*np.triu(F, 1).nonzero()):
        tips = np.flatnonzero((contacts[selected[i]] == 3) & (contacts[selected[j]] == 3))
        for line in tips:
            if line not in selected and (owner[L[line]] >= 0).all():
                extra += 1
    assert a - N[2] >= 6 * extra
    return len(selected), h, extra


def trials(name, A, n, degree):
    L, contacts = incidence(A, n, degree)
    rng = np.random.default_rng(9910)
    results = []
    for t in range(20):
        used, selected = set(), []
        for i in (range(len(L)) if t == 0 else rng.permutation(len(L))):
            if used.isdisjoint(L[i]):
                used.update(L[i])
                selected.append(i)
        results.append(check(A, L, contacts, selected))
        if t % 3 == 0:
            results.append(check(A, L, contacts, selected[:-2]))
    print(name, len(results), "packings, maxima of k, h, extra", *map(max, zip(*results)))


def controls(path):
    archive = Path(path).read_bytes()
    assert sha256(archive).hexdigest() == "3f71e2973b55087d0f6a375dd41349fab6706ccd90868fcb7a6222bb746b0d59"
    with ZipFile(BytesIO(archive)) as source:
        names = [s for s in source.namelist()
                 if "/srg243_eight/supplement/graphs/" in s and s.endswith(".edges")]
        assert len(names) == 8
        for name in names:
            i, j = np.loadtxt(BytesIO(source.read(name)), dtype=int).T
            A = np.zeros((243, 243), dtype=np.int16)
            A[i, j] = A[j, i] = 1
            trials(Path(name).stem, A, 243, 22)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    i, j = np.indices((9, 9))
    rook = ((i != j) & ((i // 3 == j // 3) | (i % 3 == j % 3))).astype(np.int16)
    trials("rook", rook, 9, 4)
    if len(sys.argv) == 2:
        controls(sys.argv[1])
