"""Finite restrictions for the proof excluding diffuse rows."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, "../work/research/erdos-endpoint-jumps/triples")
from check import excluded, links, pair, triples

COLORS = range(3)
PAIRS = [frozenset(t) for t in combinations(product(COLORS, repeat=2), 2)]


def add(i, j, vertex, pattern):
    return {tuple(sorted((3*i+s, 3*j+t, vertex))) for s, t in pattern}


def ordinary(t):
    return frozenset((u, v) for u, v in product(COLORS, repeat=2) if len({t, u, v}) == 3)


def attached(t):
    return frozenset((u, v) for u, v in product(COLORS, repeat=2)
                     if tuple(sorted((u, 3+v, t))) in triples(2))


def star():
    """A 3-star with nonempty links among its leaves."""
    def block(mask, i, j):
        return frozenset((s, t) for s, t in product(COLORS, repeat=2)
                         if mask & pair(3*i+s, 3*j+t))

    leaves = {}
    for mask in links((3, 3, 1)):
        key = (block(mask, 0, 1), block(mask, 0, 2))
        leaves.setdefault(key, []).append(block(mask, 1, 2))
    count = 0
    for (p, q), first in leaves.items():
        for (p2, r), second in leaves.items():
            if p2 != p or (q, r) not in leaves:
                continue
            for a, b, c in product(first, second, leaves[q, r]):
                edges = triples(4)
                for (i, j), x in zip(combinations(range(4), 2), [p, q, r, a, b, c]):
                    edges.update(add(i, j, 12, x))
                count += 1
                assert excluded(edges)
    print("Four-row star candidates excluded:", count)


def homogeneous():
    def whole(p):
        edges = triples(4)
        for i, j in combinations(range(4), 2):
            edges.update(add(i, j, 12, p))
        return edges

    assert {p for p in PAIRS if not excluded(whole(p))} == {ordinary(t) for t in COLORS}
    # Row zero is the test row. The three remaining rows form a homogeneous set.
    regular, special = ordinary(0), attached(0)
    base = triples(4)
    for i, j in combinations(range(1, 4), 2):
        base.update(add(i, j, 12, regular))

    def possible(p, q):
        edges = base | add(0, 1, 12, p) | add(0, 2, 12, p) | add(0, 3, 12, q)
        return not excluded(edges)

    assert {p for p in PAIRS if possible(p, p)} == {regular, special}
    for p in (regular, special):
        assert {q for q in PAIRS if possible(p, q)} == {p}
    for f, g in product((False, True), repeat=2):
        e = triples(4) | add(2, 3, 12, regular)
        for i, special_case in enumerate((f, g)):
            for j in (2, 3):
                e.update(add(i, j, 12, special if special_case else regular))
        allowed = {q for q in PAIRS if not excluded(e | add(0, 1, 12, q))}
        expected = special if f else (frozenset((v, u) for u, v in special) if g else regular)
        assert allowed == (set() if f and g else {expected})
    print("Homogeneous patterns and one- and two-row extensions checked.")


def special_link(t, flag, vertex):
    pattern = attached(t) if flag else ordinary(t)
    return (add(0, 1, vertex, pattern) | add(0, 2, vertex, pattern)
            | add(1, 2, vertex, ordinary(t)))


def inside(t, flag, vertex):
    omitted = (t + (not flag)) % 3
    return tuple([i for i in COLORS if i != omitted] + [vertex])


def label_options(a, b):
    if a == b:
        return [(None, False)]
    if (a+1) % 3 != b:
        a, b = b, a
    return [(3-a-b, False), (b, False), (a, True)]


def counts():
    old = triples(3)
    for flag in (False, True):
        base = old | special_link(0, flag, 9)
        for u, v in combinations(COLORS, 2):
            if (u, v, 9) != inside(0, flag, 9):
                assert excluded(base | {(u, v, 9)}, 10)

    cases = 0
    for w, f, g in product(COLORS, (False, True), (False, True)):
        base = old | special_link(0, f, 9) | special_link(w, g, 10)
        bound = int((not f) != (w + (not g)) % 3)
        for label, reverse in label_options(0, w):
            edges = set(base)
            if label is not None:
                edges.update({(3+label, 9, 10), (6+label, 9, 10)})
            for k in range(4):
                for subset in combinations(COLORS, k):
                    extended = edges | {(u, 9, 10) for u in subset}
                    cases += 1
                    if k > bound and not (reverse and (f or g)):
                        assert excluded(extended, 11)
                    if reverse and not f and not g and label in subset:
                        assert excluded(extended | {inside(0, f, 9)}, 11)
                        assert excluded(extended | {inside(w, g, 10)}, 11)
    print("One-vertex internal masks and pair completion tests:", cases)


if __name__ == "__main__":
    star()
    homogeneous()
    counts()
