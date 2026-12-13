"""Enumerate covered-root diagrams by first fixing the set of clean cells."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import numpy as np

from one import PAIRS, TRIANGULAR, cycle_test


def canonical(E):
    out = Counter(a for a, b in E)
    inc = Counter(b for a, b in E)
    blocks = defaultdict(list)
    for i in range(7):
        blocks[out[i], inc[i]].append(i)
    edges = set(E)
    best = 1 << 42
    for seq in product(*(permutations(blocks[t]) for t in sorted(blocks))):
        p = sum(seq, ())
        s = 0
        for i, j in reversed(TRIANGULAR):
            s = (s << 2) | int((p[i], p[j]) in edges) | 2*int((p[j], p[i]) in edges)
        best = min(best, s)
    return best


def patterns(g):
    flags = np.array([[1 << PAIRS.index(tuple(sorted([q[i], q[j]])))
                       for i, j in PAIRS] for q in permutations(range(7))])
    seen = set()
    for idx in combinations(range(21), g):
        code = sum(1 << j for j in idx)
        if code in seen:
            continue
        orbit = set(map(int, flags[:, idx].sum(axis=1)))
        assert not (seen & orbit)
        seen.update(orbit)
        yield [PAIRS[j] for j in idx]


def coverage(g):
    reps = set()
    for holes in patterns(g):
        pairs = [e for e in PAIRS if e not in holes]
        incident = [{b if a == i else a for a, b in holes if i in (a, b)} for i in range(7)]
        twins = [(i, j) for i, j in PAIRS if incident[i] - {j} == incident[j] - {i}]
        degree = np.array([6 - len(z) for z in incident], dtype=np.int8)
        for high in range(1 << (len(pairs)-15)):
            bits = np.arange(1 << 15) + (high << 15)
            out = np.zeros((len(bits), 7), np.int8)
            for k, (i, j) in enumerate(pairs):
                s = (bits >> k) & 1
                out[:, i] += 1-s
                out[:, j] += s
            ok = ((out != 1) & (degree-out != 1)).all(axis=1)
            for i, j in twins:
                ok &= out[:, i] <= out[:, j]
            for mask in bits[ok]:
                E = [e[::-1] if (int(mask) >> k) & 1 else e for k, e in enumerate(pairs)]
                if cycle_test(E):
                    reps.add(canonical(E))
    return reps


def high_sources():
    """Extra search for vertices on at least four grids with six outgoing arcs."""
    pairs = list(combinations(range(6), 2))
    flags = np.array([[1 << pairs.index(tuple(sorted([q[i], q[j]])))
                       for i, j in pairs] for q in permutations(range(6))])
    seen = set()
    reps = set()
    for g in range(4, 10):
        for idx in combinations(range(15), g):
            if sum(1 << j for j in idx) in seen:
                continue
            orbit = set(map(int, flags[:, idx].sum(axis=1)))
            assert not (seen & orbit)
            seen.update(orbit)
            edges = [e for j, e in enumerate(pairs) if j not in idx]
            bits = np.arange(1 << len(edges))
            out = np.zeros((len(bits), 6), dtype=np.int8)
            inc = np.ones_like(out)
            for k, (i, j) in enumerate(edges):
                s = (bits >> k) & 1
                out[:, i] += 1-s
                out[:, j] += s
                inc[:, i] += s
                inc[:, j] += 1-s
            for mask in bits[((out != 1) & (inc != 1)).all(axis=1)]:
                E = [e[::-1] if int(mask) >> k & 1 else e for k, e in enumerate(edges)]
                E.extend((6, i) for i in range(6))
                if cycle_test(E):
                    reps.add(canonical(E))
    return reps
