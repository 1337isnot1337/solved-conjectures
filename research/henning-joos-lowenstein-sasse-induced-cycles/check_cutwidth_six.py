"""Cross-check every local transfer using exact (selected, debt) assignments.

Usage after compiling check_cutwidth_six.cpp: python3 check_cutwidth_six.py ./check6
"""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import subprocess
import sys


@lru_cache(None)
def assignments(shape):
    # A vertex with d open edges already has 3-d neighbors.
    choices = [
        [(False, 0)] + [(True, t) for t in range(3) if t <= d and 2 - t <= 3 - d]
        for d in shape
    ]
    return [s for s in product(*choices) if sum(t for _, t in s) % 2 == 0]


def labels(shape, state):
    choices = []
    for d, (chosen, debt) in zip(shape, state):
        if d == 1:
            choices.append((1 + debt,) if chosen else (0, 1))
        else:
            choices.append((debt,))
    return set(product(*choices))


@lru_cache(None)
def ids(shape):
    words = sorted(set().union(*(labels(shape, s) for s in assignments(shape))))
    return {word: i for i, word in enumerate(words)}


def rules(p):
    m = len(p)
    for mask in range(1 << m):
        old = [i for i in range(m) if mask & (1 << i)]
        h = len(old)
        if h <= 3 and sum(p) + 3 - 2 * h <= 5:
            yield 1, [(i, m) for i in old]
    if sum(p) == 5:
        for i in range(m):
            for j in range(i, m):
                if i != j or p[i] > 1:
                    yield 2, [(i, m), (j, m + 1), (m, m + 1)]


def extend(p, count, edges, state):
    # Start new vertices with debt two if selected. Charge every new
    # edge with two selected ends to both endpoints, with no free choice.
    remaining = list(p) + [3] * count
    for i, j in edges:
        remaining[i] -= 1
        remaining[j] -= 1
    order = sorted((i for i, d in enumerate(remaining) if d), key=remaining.__getitem__)
    target = tuple(remaining[i] for i in order)
    answer = set()
    for bits in product([False, True], repeat=count):
        truth = [x for x, _ in state] + list(bits)
        debt = [d for _, d in state] + [2 * int(x) for x in bits]
        for i, j in edges:
            if truth[i] and truth[j]:
                debt[i] -= 1
                debt[j] -= 1
        if all(0 <= d <= free for d, free in zip(debt, remaining)):
            out = tuple((truth[i], debt[i]) for i in order)
            for word in labels(target, out):
                answer.add((ids(target)[word], 2 * sum(bits) - count))
    return target, answer


def check_rules(binary):
    lines = subprocess.check_output([binary, "--rules"], text=True).splitlines()
    actual = defaultdict(list)
    for line in lines:
        left, right, steps, *terms = line.split()
        p = tuple(map(int, left[1:]))
        q = tuple(map(int, right[1:]))
        table = defaultdict(set)
        for t in terms:
            i, j, score = map(int, t.split(","))
            assert i in ids(p).values() and j in ids(q).values()
            table[i].add((j, score))
        actual[p].append((q, int(steps), table))

    seen, todo = set(), {()}
    cases = peaks = 0
    while todo:
        p = todo.pop()
        seen.add(p)
        expected = list(rules(p))
        assert len(actual[p]) == len(expected), p
        for (k, edges), (q, steps, table) in zip(expected, actual[p]):
            assert k == steps
            if q not in seen:
                todo.add(q)
            peaks += int(k == 2)
            for state in assignments(p):
                target, want = extend(p, k, edges, state)
                got = set()
                for word in labels(p, state):
                    got.update(table[ids(p)[word]])
                assert q == target and got == want, (p, state, edges, got, want)
                cases += 1
    assert seen == set(actual)
    print(f"shapes={len(seen)} rules={len(lines)} peaks={peaks} assignments={cases}")


def check_rings():
    # Finite check on the terminal table in the note, in both orientations.
    rows = [
        (-4, 2, 2, 2, 2), (0, 0, 0, 4, -2), (0, 0, 0, 0, 0),
        (-2, -2, -2, 2, 2), (-2, 2, 2, 2, 0), (0, 0, 2, 2, None),
        (-2, 6, 0, 8, None), (-4, 2, 0, 2, 4),
    ]
    rows += [(a, c, b, d, e) for a, b, c, d, e in rows if b != c]
    checked = 0
    for k in range(2, 5):
        for ring in product(rows, repeat=k):
            best = max(
                sum(row[(1 - side[i-1]) * 2 + side[i]] for i, row in enumerate(ring))
                for side in product((0, 1), repeat=k)
            )
            if all(row[4] is not None for row in ring):
                best = max(best, sum(row[4] for row in ring))
            assert best >= 0 and ((best == 0) == all(row == rows[2] for row in ring))
            checked += 1
    print(f"oriented_rings={checked}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_rules(Path(sys.argv[1]).resolve())
    check_rings()
