"""Certificate checks for further grid counts. Requires NumPy only."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import json

import numpy as np

from catalog import canonical, coverage, high_sources
from faces import check_six, diagram, groups, signs, verify
from one import choices, decode, expand, pin, replay


def automorphisms(E):
    out = Counter(a for a, b in E)
    inc = Counter(b for a, b in E)
    blocks = defaultdict(list)
    for i in range(7):
        blocks[out[i], inc[i]].append(i)
    vertices = sum(blocks.values(), [])
    edges = set(E)
    for z in product(*(permutations(q) for q in blocks.values())):
        p = dict(zip(vertices, sum(z, ())))
        if all((p[a], p[b]) in edges for a, b in E):
            yield p


def encode(turns):
    return '-'.join(''.join(map(str, pi)) for pi in turns)


def image(E, axes, turns, relabel):
    """Conjugate the axis-pair transfers, allowing sign reversal at each axis."""
    result = {}
    for g, pi in zip(axes, turns):
        new_axis = relabel[E[g[0]][0]]
        images = [relabel[E[i][1]] for i in g]
        targets = [b for a, b in E if a == new_axis]
        q = tuple(targets.index(images[pi[images.index(b)]]) for b in targets)
        result[new_axis] = min(q, tuple(q.index(i) for i in range(len(q))))
    return tuple(result[E[g[0]][0]] for g in axes)


def value(matrix, rhs, weights):
    assert len(matrix) == len(rhs) < 2000
    assert abs(matrix).max() < 2000 and abs(rhs).max() < 2000
    t = np.zeros(len(matrix), np.int64)
    for key, v in weights.items():
        j = int(key)
        assert 0 <= j < len(t) and t[j] == 0 and isinstance(v, int) and abs(v) < 10**11
        t[j] = v
    return t @ matrix, int(t @ rhs)


def joint(E, data, assignments, indices, multipliers):
    """Eliminate the split-count equalities by taking a maximum for each row."""
    M, b, _, own, _ = data
    assert len(multipliers) == len(indices)+1 and len(indices) <= 7
    score, target = value(M, b, multipliers[0])
    admissible = np.ones(len(own), dtype=bool)
    for i, weights in zip(indices, multipliers[1:]):
        C, r, _, _, origin, _, _ = expand(E, data, *assignments[i], True)
        y, t = value(C[len(M):], r[len(M):], weights)
        top = np.full(len(own), -10**18, np.int64)
        np.maximum.at(top, origin, y)
        live = top != -10**18
        admissible &= live
        score[live] += top[live]
        target += t
    assert target > 0 and (score[admissible] <= 0).all()


def block(E, data):
    """Four cells carrying an alternating common column and one disjoint clean pair."""
    edges = set(E)
    W = data[4]
    for a, b in combinations(range(7), 2):
        heads = [c for c in range(7) if (a, c) in edges and (b, c) in edges]
        for c, d in combinations(heads, 2):
            if (a, b) in edges or (b, a) in edges:
                if (c, d) in edges or (d, c) in edges:
                    continue
            i, j, k, l = [E.index(pair) for pair in [(a, c), (a, d), (b, c), (b, d)]]
            if (np.array_equal(W[:, i], -W[:, j]) and np.array_equal(W[:, i], -W[:, k])
                    and np.array_equal(W[:, i], W[:, l])):
                return True
    return False


def crossed(E, data, choices, i, j):
    """Two compatible lifts of the same row with the two mixed product equations."""
    assert 0 <= i < j < len(choices)
    m = len(data[0])
    M, y, _, owners, first, U, X = expand(E, data, *choices[i], True)
    N, z, _, _, second, V, Y = expand(E, data, *choices[j], True)
    positions = defaultdict(list)
    for k, h in enumerate(second):
        positions[h].append(k)
    left, right = [], []
    for k, h in enumerate(first):
        for l in positions[h]:
            left.append(k)
            right.append(l)
    assert len(set(owners[left])) == 21
    U, X, V, Y = U[left], X[left], V[right], Y[right]
    rows = [M[:, left], N[m:, right]]
    for k in range(U.shape[1]):
        rows.append((U[:, k, None]*Y - X[:, k, None]*V).T)
        rows.append(((U[:, k, None] + X[:, k, None])*Y).T)
    matrix = np.vstack(rows)
    rhs = np.r_[y, z[m:], np.zeros(len(matrix)-len(y)-len(z)+m, np.int64)]
    return matrix, rhs, None, owners[left]


def sieve(E, data, table, remaining, counts):
    axes = sorted([g for g in groups(E, 0) if len(g) >= 3], key=len, reverse=True)
    options = []
    for group, eliminated in zip(axes, table):
        keep = []
        for pi in choices(len(group)):
            code = encode([pi])
            if code not in eliminated:
                keep.append(pi)
                continue
            replay(E, pin(data, group, pi), [(group, pi)], eliminated.pop(code), counts)
        assert not eliminated
        if not keep:
            assert not remaining
            return
        options.append(keep)
    assert len(options) == len(axes)
    syms = list(automorphisms(E))
    seen = set()
    for turns in product(*options):
        if turns in seen:
            continue
        seen.update(image(E, axes, turns, q) for q in syms)
        chosen = list(zip(axes, turns))
        pinned = data
        for group, pi in chosen:
            pinned = pin(pinned, group, pi)
        node = remaining.pop(encode(turns))
        if node[0] == 'j':
            joint(E, pinned, chosen, node[1], node[2])
            counts['j'] += 1
        elif node[0] == 'c':
            verify(crossed(E, pinned, chosen, node[1], node[2]), node[3])
            counts['c'] += 1
        elif node[0] == 'block':
            assert block(E, pinned)
            counts['block'] += 1
        elif node[0] == 'triad':
            assert E == decode(2931409920340)
            assert turns == ((1, 0, 3, 2, 5, 4),)
            counts['triad'] += 1
        elif node[0] == 's':
            verify(expand(E, pinned, *chosen[node[1]], True), node[2])
            counts['x'] += 1
        else:
            assert node[0] in ('d', 'w')
            replay(E, pinned, chosen, node, counts)
    assert not remaining


def verify_count(g, covered=()):
    folder = Path(__file__).parent
    name = 'high.json.gz' if g == 0 else f'grids-{g}.json.gz'
    with gzip.open(folder / name, 'rt') as f:
        proofs = json.load(f)
    reps = high_sources() if g == 0 else coverage(g)
    label = "Six outgoing arcs and at least four grids" if g == 0 else f"{g} grids"
    print(label, "root diagrams", len(reps), flush=True)
    previous = set()
    for diagram_code in covered:
        reps.remove(diagram_code)
    counts = Counter()
    for key, node in proofs.items():
        E = decode(int(key))
        if g == 0:
            assert len(E) <= 17 and any(len(z) == 6 for z in groups(E, 0))
        else:
            assert 21 - len(E) == g
        code = canonical(E)
        reps.remove(code)
        if g == 0 and len(E) == 17:
            previous.add(code)
        data = diagram(E)
        if node[0] == 'sieve':
            sieve(E, data, node[1], node[2], counts)
        else:
            replay(E, data, [], node, counts)
    if g == 4:
        last = decode(182715067048)
        clean = [(0, 1), (4, 5), (4, 6), (5, 6)]
        assert set(last) == {(j, i) for i, j in combinations(range(7), 2) if (i, j) not in clean}
        assert reps == {canonical(last)}
        print('Four-grid exception for the mark argument', 182715067048, flush=True)
    else:
        assert not reps
    assert counts['triad'] == (g == 3)
    print('Checked', len(proofs), 'root diagrams, leaf counts', dict(counts), flush=True)
    return previous


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not disable Python assertions')
    with gzip.open(Path(__file__).with_name('proofs.json.gz'), 'rt') as f:
        check_six(json.load(f)['six'])
    verify_count(2)
    six_out = verify_count(0)
    assert len(six_out) == 189
    verify_count(3)
    verify_count(4, six_out)
