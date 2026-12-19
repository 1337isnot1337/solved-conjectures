"""Extend the covered-square inequality test to roots with exactly one clean cell."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

import numpy as np

from faces import PAIRS, basis, cycles, diagram, groups, signs, verify

TRIANGULAR = [(i, j) for j in range(1, 7) for i in range(j)]


def decode(code):
    E = []
    for n, edge in enumerate(TRIANGULAR):
        d = code >> (2 * n) & 3
        assert d != 3
        if d:
            E.append(edge if d == 1 else edge[::-1])
    return E


def canonical(E):
    """The missing pair goes first. Sort each block by outdegree."""
    out = Counter(a for a, _ in E)
    vertices = next(pair for pair in PAIRS if pair not in E and pair[::-1] not in E)
    classes = defaultdict(list)
    for i in range(7):
        classes[i not in vertices, out[i]].append(i)
    pairs = PAIRS[1:]
    edges = set(E)
    return min(sum(((p[j], p[i]) in edges) << t for t, (i, j) in enumerate(pairs))
               for blocks in product(*(permutations(classes[k]) for k in sorted(classes)))
               for p in [sum(blocks, ())])


def cycle_test(E):
    """A circulation nonzero on each arc in turn must survive removal of opposite roles."""
    for a, b in E:
        tails = {a}
        heads = set()
        while True:
            h = {j for i, j in E if i in tails and j != a and (i, j) != (a, b)}
            if b in h:
                break
            if h == heads:
                return False
            heads = h
            tails.update(i for i, j in E if j in heads and i != b)
    return True


def one_grid():
    """Label the unique clean cell 01 and traverse all 2^20 directions."""
    reps = set()
    for hi in range(16):
        masks = np.arange(1 << 16) + (hi << 16)
        out = np.zeros((len(masks), 7), np.int8)
        for n, (i, j) in enumerate(PAIRS[1:]):
            bit = (masks >> n) & 1
            out[:, i] += 1 - bit
            out[:, j] += bit
        indeg = np.array([5, 5, 6, 6, 6, 6, 6]) - out
        ok = ((out != 1) & (indeg != 1)).all(axis=1)
        ok &= (out[:, 0] <= out[:, 1]) & (np.diff(out[:, 2:], axis=1) >= 0).all(axis=1)
        for u in masks[ok]:
            E = [e[::-1] if (int(u) >> k) & 1 else e for k, e in enumerate(PAIRS[1:])]
            if cycle_test(E):
                reps.add(canonical(E))
    return reps


@lru_cache(None)
def choices(k):
    """Permuting the sign convention replaces the whole permutation by its inverse."""
    out = []
    for p in permutations(range(k)):
        if any(i == x for i, x in enumerate(p)):
            continue
        if k == 6 and len(list(cycles(p))) == 1:
            continue  # the separate six-cycle certificate
        if p <= tuple(p.index(i) for i in range(k)):
            out.append(p)
    return out


def pin(data, group, pi):
    M, b, _, own, W = data
    mask = np.ones(len(own), bool)
    extra = []
    for C in cycles(pi):
        arc = [group[i] for i in C]
        mask &= W[:, arc].sum(axis=1) == 0
        for i in C:
            e, f, h = group[i], group[pi[i]], group[pi.index(i)]
            mask &= (own != e) | (W[:, f] != 0) | (W[:, h] != 0)
            if f != h:
                extra.append((own == e) * W[:, f])
    return (np.vstack([M] + extra)[:, mask], np.r_[b, np.full(len(extra), 2, int)],
            None, own[mask], W[mask])


@lru_cache(maxsize=64)
def moving_words(pi):
    """Marginal equations on the moving axes only, in the order given by pi."""
    k = len(pi)
    pairs = list(combinations(range(k), 2))
    subsets = [a for i in range(max(k-4, 0), 3) for a in combinations(range(k), i)]
    comps = list(cycles(pi))
    columns = []
    lookup = defaultdict(list)
    for I, J, K in product(subsets, repeat=3):
        if len(I) + len(J) + len(K) != k:
            continue
        if len(set(I) & set(J)) + len(set(I) & set(K)) + sum(pi[i] in K for i in J) > 1:
            continue
        w = tuple((i in I) + (i in J) + (i in K) - 1 for i in range(k))
        if any(sum(w[i] for i in C) for C in comps):
            continue
        z = np.zeros(3 * (k + len(pairs) + k*k), np.int64)
        for t, pair in enumerate([I, J, K]):
            for i in pair:
                z[t*k+i] = 1
            if len(pair) == 2:
                z[3*k+t*len(pairs)+pairs.index(pair)] = 1
        for t, (U, V) in enumerate([(I, J), (I, K), (J, K)]):
            for i, j in product(U, V):
                z[3*(k+len(pairs))+t*k*k+i*k+j] = 1
        x = [int(l in J)-int(l in K) for l in range(k)]
        lookup[(I, w)].append((len(columns), x))
        columns.append(z)
    b = [20]*(3*k) + [4]*(3*len(pairs))
    for d in range(3):
        for i, j in product(range(k), repeat=2):
            direct = pi[i] == j if d == 2 else i == j
            via = (pi[j] == i, pi[i] == j, i == j)[d]
            b.append(2 if direct else 6 if via else 8)
    columns.append(np.zeros(len(b), dtype=np.int64))  # near site, no word
    return np.array(columns).T, np.array(b), dict(lookup)


def expand(E, data, group, pi, signed):
    M, b, _, own, W = data
    cells = E + [e for e in PAIRS if e not in E and e[::-1] not in E]
    F, r, lookup = moving_words(pi)
    a = E[group[0]][0]
    first = [tuple(j for j, i in enumerate(group) if E[i][1] in h) for h in cells]
    origin, word, U, X = [], [], [], []
    zero = np.zeros(len(group), dtype=np.int64)

    def add(row, index, u, x):
        origin.append(row)
        word.append(index)
        U.append(u)
        X.append(x)

    for row, i in enumerate(own):
        if a not in cells[i]:
            key = (first[i], tuple(W[row, group]))
            for w, x in lookup.get(key, ()):
                add(row, w, zero, x)
        elif i not in group:
            add(row, -1, zero, zero)
        else:
            k = group.index(i)
            for l, sign in ((pi[k], 1), (pi.index(k), -1)):
                if W[row, group[l]]:
                    u = zero.copy()
                    u[k] = sign
                    x = u.copy()
                    x[l] = -sign
                    add(row, -1, u, x)
    rows = [M[:, origin], F[:, word]]
    own, W = own[origin], W[origin]
    if signed and len(own):
        X, U = np.array(X), np.array(U)
        baseline = np.array([[2*(e == f) + int(set(e).isdisjoint(f)) for f in cells]
                             for e in cells])
        D = baseline[own]
        D[:, :len(E)] += W
        assert np.array_equal(abs(X), D[:, group] == 1)
        _, free = basis(E)
        indicator = own[:, None] == np.arange(21)
        for j in range(len(group)):
            rows.extend([U[:, j][None],
                         ((X[:, j] + 4*U[:, j])[:, None] * W[:, free]).T,
                         (indicator * X[:, j, None] - U[:, j, None] * D).T])
    out = np.vstack(rows)
    rhs = np.r_[b, r, np.zeros(len(out)-len(b)-len(r), np.int64)]
    return out, rhs, None, own, np.array(origin, dtype=int), U, X


def replay(E, data, chosen, node, counts):
    method = node[0]
    if method == 'split':
        a, kids = node[1:]
        group = groups(E, 0)[a]
        assert 0 <= a < 7 and 3 <= len(group) <= 6 and all(group != g for g, _ in chosen)
        for pi in choices(len(group)):
            child = kids.pop(''.join(map(str, pi)))
            replay(E, pin(data, group, pi), chosen+[(group, pi)], child, counts)
        assert not kids
        return
    if method == 'd':
        system = data
    elif method == 'w':
        system = signs(E, data)
    elif method in ('p', 'x'):
        system = expand(E, data, *chosen[-1], method == 'x')
    else:
        assert method.startswith('X')
        options = chosen + [(g, (1, 2, 0)) for g in groups(E, 0) if len(g) == 3]
        system = expand(E, data, *options[int(method[1:])], True)
        method = 'x'
    verify(system, node[1])
    counts[method] += 1


if __name__ == '__main__':
    import gzip
    import json
    from pathlib import Path
    from faces import check_six

    if not __debug__:
        raise SystemExit('Do not disable Python assertions')
    folder = Path(__file__).parent
    with gzip.open(folder / 'proofs.json.gz', 'rt') as f:
        check_six(json.load(f)['six'])
    with gzip.open(folder / 'one-grid.json.gz', 'rt') as f:
        proofs = json.load(f)
    needed = one_grid()
    print('Root diagrams after the cycle test', len(needed), flush=True)
    counts = Counter()
    for raw, tree in proofs.items():
        E = decode(int(raw))
        assert len(E) == 20
        needed.remove(canonical(E))
        replay(E, diagram(E), [], tree, counts)
    assert not needed
    print('Verified', len(proofs), 'diagrams with leaf counts', dict(counts))
