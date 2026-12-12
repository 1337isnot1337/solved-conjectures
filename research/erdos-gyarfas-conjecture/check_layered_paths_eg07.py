#!/usr/bin/env python3
"""Finite controls for the two-copy lemma and its use on ordered paths."""

from collections import Counter
from itertools import permutations, product
from random import Random

from check_fan_covers_eg07 import one_cycle


def swap_order(h, counts):
    """Each directed edge in cyclic order is a pair of ports 2*site+side."""
    n = len(h)
    owner = {v: i for i, edge in enumerate(h) for v in edge}
    assert set(owner) == set(range(2 * n))
    assert all(h[i - 1][1] // 2 == h[i][0] // 2 for i in range(n))
    unseen = set(range(n))
    marks = set()
    opposite = None
    while unseen:
        first = min(unseen)
        marks.add(first)
        v = h[first][0]
        while owner[v] in unseen:
            i = owner[v]
            unseen.remove(i)
            u, w = h[i]
            if v == w:
                opposite = i
            v = u if v == w else w
            v = (v + (1 if v % 2 else -1)) % (2 * n)
        assert v == h[first][0]
    counts["single circuit"] += int(len(marks) == 1)
    if (n - len(marks)) % 2:
        assert opposite is not None and opposite not in marks
        marks.add(opposite)
        counts["parity repair"] += 1
    first_copy = {}
    bit = 0
    for i, (v, _) in enumerate(h):
        first_copy[v // 2] = bit ^ (v % 2)
        bit ^= int(i not in marks)
    assert bit == 0
    return first_copy


def check_doubled(h, first):
    # Assemble all 4n ports and all edges, with no contraction or head shift.
    n = len(h)
    adj = [[] for _ in range(4 * n)]

    def add(u, v):
        adj[u].append(v)
        adj[v].append(u)

    def position(v, copy):
        return 4 * (v // 2) + 2 * (copy ^ first[v // 2]) + v % 2

    for i in range(n):
        add(4 * i + 1, 4 * i + 2)
        add(4 * i + 3, (4 * i + 4) % (4 * n))
    for v, w in h:
        for copy in range(2):
            add(position(v, copy), position(w, copy))
    assert all(len(a) == 2 for a in adj)
    seen, queue = {0}, [0]
    for v in queue:
        for w in adj[v]:
            if w not in seen:
                queue.append(w)
                seen.add(w)
    assert len(seen) == 4 * n


def cycles():
    counts = Counter()
    for n in range(3, 8):
        for tail in permutations(range(1, n)):
            if tail[0] > tail[-1]:
                continue
            order = (0,) + tail
            for sides in product(range(2), repeat=n):
                h = [(2 * v + sides[i], 2 * order[(i + 1) % n] + 1 - sides[(i + 1) % n])
                     for i, v in enumerate(order)]
                check_doubled(h, swap_order(h, counts))
                counts[n] += 1
    print("Cycle pairs", dict(counts), flush=True)


def path_pairs(s, order, direction, comparisons, counts):
    # Names (p,i) denote edge i of path p in the first pair.
    groups = []
    mate, port = {}, {}
    for site, i in enumerate(order):
        group = []
        for p in (direction[i], 1 - direction[i]):
            edges = [(p, j) for j in (i - 1, i) if 0 <= j < s]
            group.extend(edges[::-1] if 0 < i < s and comparisons[i - 1] else edges)
        groups.append(group)
        for v, e in ((2 * site, group[0]), (2 * site + 1, group[-1])):
            mate.setdefault(e, []).append(v)
            port[v] = e
        if len(group) == 4:
            a, b = group[1:3]
            mate.setdefault(a, []).append(b)
            mate.setdefault(b, []).append(a)
    assert len(mate) == 2 * s and all(len(x) == 2 for x in mate.values())

    def other(v):
        prev, now = v, port[v]
        while isinstance(now, tuple):
            a, b = mate[now]
            prev, now = now, a if prev == b else b
        return now

    # Follow the suppressed cycle on layers before the two-copy construction.
    h, v = [], 0
    for _ in range(s + 1):
        u = other(v)
        h.append((v, u))
        v = u ^ 1
    assert v == 0
    first = swap_order(h, counts)
    # Recheck on original names, including every inside-pair join.
    word = [(copy, p, i) for site, group in enumerate(groups)
            for copy in (first[site], 1 - first[site]) for p, i in group]
    assert one_cycle(word)
    counts["path pairs"] += 1


def paths():
    counts = Counter()
    rng = Random(296)
    for s in range(2, 7):
        for bits in product(range(2), repeat=2 * s):
            order = list(range(s + 1))
            rng.shuffle(order)
            path_pairs(s, order, bits[:s + 1], bits[s + 1:], counts)
    for s in (10, 25, 64, 128):
        for _ in range(100):
            order = list(range(s + 1))
            rng.shuffle(order)
            bits = rng.choices((0, 1), k=2 * s)
            path_pairs(s, order, bits[:s + 1], bits[s + 1:], counts)
    print("Path tests", dict(counts), flush=True)


if __name__ == "__main__":
    cycles()
    paths()
