"""Exact integer checks for covered-square root diagrams. Only NumPy is needed."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial

import numpy as np


PAIRS = list(combinations(range(7), 2))
AXES = range(7)


def tournaments():
    """All 2^21 orientations, quotienting after degree sorting."""
    bitcounts = Counter()
    for high in range(16):
        flags = (high << 17) + np.arange(1 << 17)
        indeg = np.zeros((len(flags), 7), np.int8)
        for bit, (i, j) in enumerate(PAIRS):
            d = (flags >> bit) & 1
            indeg[:, i] += d
            indeg[:, j] += 1 - d
        ok = ((indeg != 1) & (indeg != 5)).all(axis=1)
        for x in flags[ok & (np.diff(indeg, axis=1) >= 0).all(axis=1)]:
            bitcounts[int(x)] = 1
        bitcounts[-1] += int(ok.sum())
    count = bitcounts.pop(-1)
    covered = set()
    total = 0
    for x in sorted(bitcounts):
        if x in covered:
            continue
        E = arcs(x)
        score = Counter(b for a, b in E)
        parts = [[i for i in AXES if score[i] == s] for s in sorted(set(score[i] for i in AXES))]
        orbit = set()
        aut = []
        for blocks in product(*(permutations(z) for z in parts)):
            p = sum(blocks, ())
            edges = set((p[a], p[b]) for a, b in E)
            y = sum(((j, i) in edges) << k for k, (i, j) in enumerate(PAIRS))
            orbit.add(y)
            if y == x:
                aut.append(p)
        assert not (orbit & covered) and orbit <= bitcounts.keys()
        covered.update(orbit)
        total += factorial(7) // len(aut)
        yield x, E, aut
    assert len(covered) == len(bitcounts) and total == count


def arcs(x):
    return [(j, i) if x >> k & 1 else (i, j) for k, (i, j) in enumerate(PAIRS)]


def groups(E, role):
    return [[i for i, edge in enumerate(E) if edge[role] == a] for a in AXES]


def basis(E):
    """Return an integer matrix C with every circulation w = C w_free."""
    H = np.zeros((14, len(E)), np.int64)
    for i, (a, b) in enumerate(E):
        H[a, i], H[b + 7, i] = 1, -1
    pivots = []
    for i in range(len(E)):
        p = len(pivots)
        rows = np.flatnonzero(H[p:, i]) + p
        if len(rows):
            j = rows[0]
            H[[p, j]] = H[[j, p]]
            assert abs(H[p, i]) == 1
            H[p] *= H[p, i]
            v = H[:, i].copy()
            v[p] = 0
            H -= v[:, None] * H[p]
            pivots.append(i)
    free = [i for i in range(len(E)) if i not in pivots]
    C = np.zeros((len(E), len(free)), np.int64)
    C[free, :] = np.eye(len(free), dtype=int)
    C[pivots, :] = -H[:len(pivots), free]
    return C, free


def diagram(E):
    C, free = basis(E)
    ternary = (np.arange(3**len(free))[:, None] // 3**np.arange(len(free))) % 3 - 1
    W = ternary @ C.T
    W = W[(abs(W) <= 1).all(axis=1)]
    cells = E + [e for e in PAIRS if e not in E and e[::-1] not in E]
    allowed = []
    for i, (a, b) in enumerate(cells):
        ok = W[:, i] == -1 if i < len(E) else np.ones(len(W), bool)
        for j, (c, d) in enumerate(E):
            if i != j:
                if i < len(E) and (a == c or b == d):
                    ok &= W[:, j] >= 0
                elif a in (c, d) or b in (c, d):
                    ok &= W[:, j] == 0
        allowed.append(W[ok])
    own = np.repeat(np.arange(21), list(map(len, allowed)))
    W = np.vstack(allowed)
    F = W[:, free]
    indicators = (np.arange(21)[:, None] == own).astype(np.int64)
    rows = list(indicators)
    for i in range(21):
        if i in free:
            continue
        v = indicators[i] - C[i] @ indicators[free] if i < len(E) else indicators[i]
        rows.extend(v * F.T)
    for i in free:
        rows.extend((W[:, i] + 7 * indicators[i]) * F.T)
    M = np.array(rows)
    b = np.zeros(len(rows), np.int64)
    b[:21] = 4
    return M, b, None, own, W


def signs(E, data):
    M, b, _, own, W = data
    cells = E + [e for e in PAIRS if e not in E and e[::-1] not in E]
    L = []
    for group in groups(E, 0):
        if len(group) != 3:
            continue
        s = sum((own == i) * (W[:, group[k-1]] - W[:, group[(k+1) % 3]])
                for k, i in enumerate(group))
        for i in group:
            D = np.array([int(set(E[i]).isdisjoint(f)) + 2*(E[i] == f)
                          for f in cells])[own] + W[:, i]
            fixed = s * ((own == i).astype(int) - ((own != i) & (D == 1)))
            U = (own == i) * s
            unknown = (D == 1) & (fixed == 0)
            for col in W.T:
                term = (fixed + 4 * U) * col
                slack = unknown * abs(col)
                if np.any(term):
                    L.extend([term - slack, -term - slack])
    return M, b, np.array(L) if L else None, own


def permlist(E, aut):
    """Source axis is 0. Enumerate signed-mate axis permutations up to inversion
    and diagram relabelings. No cycle of length one is allowed."""
    assert len(groups(E, 0)[0]) == 6
    seen = set()
    for pi in permutations(range(6)):
        if any(i == j for i, j in enumerate(pi)) or pi in seen:
            continue
        orbit = set()
        for p in aut:
            assert p[0] == 0
            r = [x-1 for x in p[1:]]
            t = tuple(r[pi[r.index(i)]] for i in range(6))
            orbit.update([t, tuple(t.index(i) for i in range(6))])
        assert not (orbit & seen)
        seen.update(orbit)
        yield pi
    assert len(seen) == 265


def cycles(pi):
    used = set()
    for i in range(len(pi)):
        if i not in used:
            cycle = []
            while i not in used:
                used.add(i)
                cycle.append(i)
                i = pi[i]
            yield cycle


def word_table(pi):
    pairs = list(combinations(range(6), 2))
    components = list(cycles(pi))
    columns = []
    keys = []
    for I, J, K in product(pairs, repeat=3):
        if sum(i in J or i in K for i in I) + sum(pi[i] in K for i in J) > 1:
            continue
        w = tuple((i in I) + (i in J) + (i in K) - 1 for i in range(6))
        if 2 in w or any(sum(w[i] for i in z) for z in components):
            continue
        col = np.zeros(153, np.int64)
        for d, pair in enumerate((I, J, K)):
            col[d * 15 + pairs.index(pair)] = 1
        for d, (U, V) in enumerate(((I, J), (I, K), (J, K))):
            for i, j in product(U, V):
                col[45 + d * 36 + 6*i + j] = 1
        columns.append(col)
        keys.append((I, w))
    b = [4] * 45
    for d in range(3):
        for i, j in product(range(6), repeat=2):
            direct = pi[i] == j if d == 2 else i == j
            via = (pi[j] == i, pi[i] == j, i == j)[d]
            b.append(2 if direct else 6 if via else 8)
    return np.array(columns).T, np.array(b), keys


def joint(E, data, pi):
    M, b, _, own, W = data
    F, r, keys = word_table(pi)
    # The convention for the 21 pairs puts (0,1), ..., (0,6) first.
    assert E[:6] == [(0, i+1) for i in range(6)]
    lookup = defaultdict(list)
    for j, key in enumerate(keys):
        lookup[key].append(j)
    origin, word = [], []
    for j, i in enumerate(own):
        if i < 6:
            if W[j, pi[i]] or W[j, pi.index(i)]:
                origin.append(j)
                word.append(-1)
        else:
            I = tuple(sorted(a-1 for a in E[i]))
            for k in lookup[(I, tuple(W[j, :6]))]:
                origin.append(j)
                word.append(k)
    F = np.column_stack([F, np.zeros(len(F), np.int64)])
    rows = [M[:, origin], F[:, word]]
    b = [b, r]
    for i in range(6):
        if pi[pi[i]] != i:
            rows.append(((own[origin] == i) * W[origin, pi[i]])[None])
            b.append([2])
    return np.vstack(rows), np.concatenate(b), None, own[origin]


def verify(system, proof):
    M, b, L, own = system[:4]
    if len(set(own)) < 21:
        assert proof == {}
        return
    if L is not None:
        M = np.vstack([M, L])
    assert max(M.shape[0], abs(M).max(), abs(b).max()) < 2000
    t = np.zeros(len(M), np.int64)
    for i, v in proof.items():
        i = int(i)
        assert 0 <= i < len(t) and not t[i] and isinstance(v, int) and 0 < abs(v) < 10**11
        t[i] = v
    assert (t[len(b):] <= 0).all()
    assert (t @ M <= 0).all() and t[:len(b)] @ b > 0


def check_six(proof):
    F, b, _ = word_table((1, 2, 3, 4, 5, 0))
    assert F.shape == (153, 1053)
    t = np.zeros(len(F), np.int64)
    for key, v in proof.items():
        j = int(key)
        assert 0 <= j < len(t) and not t[j] and isinstance(v, int) and 0 < abs(v) < 10**11
        t[j] = v
    assert (t @ F <= 0).all() and t @ b > 0


def main():
    import gzip
    import json
    from pathlib import Path
    with gzip.open(Path(__file__).with_name('proofs.json.gz'), 'rt') as f:
        proofs = json.load(f)
    check_six(proofs.pop('six'))
    count = Counter()
    for x, E, aut in tournaments():
        method, proof = proofs.pop(str(x))
        data = diagram(E)
        count[method] += 1
        if method == 'direct':
            verify(data, proof)
        elif method == 'signs':
            verify(signs(E, data), proof)
        else:
            assert method == 'joint'
            for pi in permlist(E, aut):
                if len(list(cycles(pi))) == 1:
                    continue
                key = ''.join(map(str, pi))
                verify(joint(E, data, pi), proof.pop(key))
                count['permutations'] += 1
            assert not proof
    assert not proofs
    print('Verified the six-cycle contradiction and', dict(count))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Do not disable Python assertions")
    main()
