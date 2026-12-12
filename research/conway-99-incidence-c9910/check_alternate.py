"""Local affine permutation sums and split tables in arbitrary affine charts."""
from collections import Counter
from itertools import combinations, permutations, product

import numpy as np

from check_affine import EDGES, sign_classes, translation_basis, translation_tables


XY = np.array(list(product(range(3), repeat=2)), dtype=np.int16)
CODE = np.array([3, 1])
AXES = XY[[1, 3, 4, 5]]
GL = np.array([((a, b), (c, d)) for a, b, c, d in product(range(3), repeat=4)
               if (a * d - b * c) % 3], dtype=np.int16)
MAPS = np.array([((XY @ g.T + v) % 3) @ CODE for g in GL for v in XY])
SITES = np.arange(9)
FIX = (MAPS == SITES).sum(axis=1)
CELLS = 9 * SITES + MAPS


def axis(v):
    return next(i for i, x in enumerate(AXES) if np.all(v == x) or np.all((v + x) % 3 == 0))


DIR = np.array([[axis(g @ x % 3) for x in AXES] for g in GL])
SIGN = np.array([int(g[0, 0] * g[1, 1] - g[0, 1] * g[1, 0]) % 3 for g in GL])
MINUS = [next((i for i, x in enumerate(AXES) if not ((g @ x + x) % 3).any()), -1)
         for g in GL]
# Split b has 0 and b+1 in the same part. Determine the image of split zero.
SHIFT = np.array([next(i - 1 for i in (1, 2, 3) if (i in p[:2]) == (0 in p[:2]))
                  for p in DIR])


def triple_partitions():
    """Test the transitivity condition on all 280 partitions into triples."""
    x, y = np.indices((9, 9))
    r = ((x != y) & ((x // 3 == y // 3) | (x % 3 == y % 3))).astype(np.int16)
    norms = Counter()
    for a, b in combinations(range(1, 9), 2):
        rest = sorted(set(range(9)) - {0, a, b})
        for c, d in combinations(rest[1:], 2):
            second = {rest[0], c, d}
            p = np.zeros((9, 3), dtype=np.int16)
            p[[0, a, b], 0] = 1
            p[sorted(second), 1] = 1
            p[sorted(set(rest) - second), 2] = 1
            e = 3 * (r @ p) - p @ (p.T @ r @ p)
            variances = (e * e).sum(axis=1)
            if np.all(variances == variances[0]):
                assert not e.any()
            norms[bool(e.any())] += 1
    assert norms == {False: 4, True: 276}
    print("Triple partitions", dict(norms), flush=True)


def grids():
    """All 9!/72 distinct rook graphs, retaining the mod-three candidates."""
    candidates = []
    x, y = np.indices((9, 9))
    rook = ((x != y) & ((x // 3 == y // 3) | (x % 3 == y % 3))).astype(np.int16)
    seen = set()
    for p in permutations(range(9)):
        if p[0] or p[1] > p[2] or p[3] > p[6] or p[1] > p[3]:
            continue
        inv = np.argsort(p)
        r = rook[np.ix_(inv, inv)]
        seen.add(r.tobytes())
        defect = (r @ XY - XY) % 3
        if not np.all(defect == defect[0]):
            continue
        counts = tuple(int(r[SITES, ((XY + a) % 3) @ CODE].sum()) for a in AXES)
        typ = [(0, 0, 9, 9), (3, 3, 3, 9), (0, 6, 6, 6)].index(tuple(sorted(counts)))
        candidates.append((typ, counts, r))
    assert len(seen) == 5040
    assert Counter(t for t, _, _ in candidates) == {0: 6, 1: 24, 2: 24}
    return sorted(candidates, key=lambda x: x[0])


def pairs_up_to_affine(candidates):
    labels = {r.tobytes(): i for i, (_, _, r) in enumerate(candidates)}
    action = [[labels[r[np.ix_(p, p)].tobytes()] for p in MAPS] for _, _, r in candidates]
    seen = set()
    for i in range(len(candidates)):
        for j in range(i, len(candidates)):
            if (i, j) in seen:
                continue
            seen.update(tuple(sorted((a, b))) for a, b in zip(action[i], action[j]))
            yield candidates[i], candidates[j]
    assert len(seen) == 54 * 55 // 2


def decompositions(cap):
    """Multisets of nine affine permutation matrices with the prescribed sum."""
    cells = CELLS.tolist()
    available = [0] * 81
    for k, support in enumerate(cells):
        for i in support:
            available[i] |= 1 << k

    def visit(left, live, selected):
        if len(selected) == 9:
            assert not any(left)
            yield selected
            return
        pivot = min((i for i in range(81) if left[i]), key=lambda i: (available[i] & live).bit_count())
        choices = available[pivot] & live
        while choices:
            bit = choices & -choices
            k = bit.bit_length() - 1
            nxt, pool = left.copy(), live
            for i in cells[k]:
                nxt[i] -= 1
                if nxt[i] == 0:
                    pool &= ~available[i]
            yield from visit(nxt, pool, selected + [k])
            # Later branches at this node can omit k. The first branch allowed repeats.
            live ^= bit
            choices ^= bit

    live = (1 << len(MAPS)) - 1
    for i in np.flatnonzero(cap.ravel() == 0):
        live &= ~available[i]
    yield from visit(cap.ravel().tolist(), live, [])


def check_local(left, right, path):
    i, a, _ = left
    j, b, _ = right
    linear = np.asarray(path) // 9
    s, t = SIGN[linear], SHIFT[linear]
    u = int((s == 2).sum())
    assert u % 3 == 0
    assert t.sum() % 3 == 0 and (t * s).sum() % 3 == 0
    assert (t @ t - i - j) % 3 == 0
    if not j:
        return
    d = b.index(9 if j == 1 else 0)
    moved = DIR[linear, d] != d
    v = np.array([MINUS[g] for g in linear])
    f = FIX[path]
    if (i, j) == (0, 2):
        assert moved.sum() % 3 == 0
    if u >= 6 and i == j:
        assert a.index(9 if i == 1 else 0) == d and not moved.any()
    if u >= 6 and (i, j) == (0, 1):
        assert a[d] == 0
        assert all(v[k] != d for k in range(9) if s[k] == 2 and f[k] == 0)
    if u != 9:
        return
    if i:
        assert a.index(9 if i == 1 else 0) == d
        if i == j:
            assert sorted(f) == [0] * 6 + [3] * 3
            assert np.all((v == d) == (f == (0 if i == 1 else 3)))
        return
    if j == 1:
        assert sorted(f) == [0] * 6 + [3] * 3
        assert np.all(~moved | (f == 3))
        assert all(v[k] != d and a[v[k]] == 0 for k in np.flatnonzero(moved))
        assert len(set(v[f == 0])) >= 2
    if j == 2:
        assert a[d] == 9 and np.all((f != 3) | (~moved & (v != d)))
        assert set(f[moved]) in (set(), {0}, {1})
        assert np.count_nonzero(moved & (f == 1)) <= 3
        assert np.count_nonzero(moved & (f == 0)) <= 6
        assert all(a[v[k]] == 9 and v[k] != d for k in np.flatnonzero(moved & (f == 0)))
        if moved.any():
            assert ((f == 0) & ~moved).sum() <= 4
            if ((f == 0) & ~moved).sum() == 4:
                assert sorted(f[moved]) == [1, 1, 1]


def local():
    summary = Counter()
    for left, right in pairs_up_to_affine(grids()):
        i, j = left[0], right[0]
        cap = 2 - np.eye(9, dtype=np.int16) - left[2] - right[2]
        for path in decompositions(cap):
            check_local(left, right, path)
            summary[i, j] += 1
    print("Local decompositions", dict(summary), flush=True)


def global_tables():
    for n, s in sign_classes():
        u = (9 - s * (s @ s)) // 2
        summaries = Counter()
        for t in translation_tables(translation_basis(s), varying_grids=True):
            root = (t[:, 0] @ t[:, 1] + t[0, 1] ** 2) % 3
            kind = ((t * t).sum(axis=0) - root) % 3
            kind[10] = root
            if not kind.any():
                continue
            profile = tuple(int((kind == x).sum()) for x in range(3))
            summaries[profile] += 1
            assert (n, profile) in [(92, (3, 0, 8)), (119, (6, 5, 0))]
            for i, j in EDGES:
                if kind[i] == kind[j] != 0:
                    assert u[i, j] >= (9 if n == 119 else 6)
                if n == 119 and kind[i] != kind[j]:
                    assert u[i, j] >= 6
        print(n, "nonaligned", dict(summaries), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    triple_partitions()
    local()
    global_tables()
