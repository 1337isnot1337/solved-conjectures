#!/usr/bin/env python3
"""Replay physical symmetric differences of an ear and an alternating cycle."""
from collections import defaultdict
from itertools import permutations
from random import Random


def edge(a, b):
    return frozenset((a, b))


def edges(word, cyclic=False):
    if cyclic:
        word = word + word[:1]
    return {edge(a, b) for a, b in zip(word, word[1:])}


def block_word(blocks):
    return [(x, side) for x in blocks for side in (0, 1)]


def distances(graph, root):
    out = {root: 0}
    queue = [root]
    for v in queue:
        for w in graph[v]:
            if w not in out:
                out[w] = out[v] + 1
                queue.append(w)
    return out


def check(sizes, gaps, perm, detours, tails, verify_shortest=False):
    runs = [[(1, i, j) for j in range(n)] for i, n in enumerate(sizes)]
    cgaps = [[(2, i, j) for j in range(n)] for i, n in enumerate(gaps)]
    pgaps = [[(3, i, j) for j in range(n)] for i, n in enumerate(detours)]
    c = [v for i in range(len(sizes)) for v in runs[i] + cgaps[i]]
    p = ([(4, 0, j) for j in range(tails[0])]
         + [v for i, k in enumerate(perm)
            for v in runs[k] + (pgaps[i] if i < len(pgaps) else [])]
         + [(4, 1, j) for j in range(tails[1])])
    start, end = ((0, 0, 0), 1), ((0, 1, 0), 0)
    cw = block_word(c)
    C = edges(cw, True)
    P = edges([start] + block_word(p) + [end])
    all_edges = P | C
    assert all(len(e) == 2 and sum(v[1] for v in e) == 1 for e in all_edges)
    M = {edge((x, 0), (x, 1)) for x in set(c + p)}
    flip = M ^ C
    incident = defaultdict(set)
    for e in flip:
        for v in e:
            incident[v].add(e)
    assert all(len(incident[v]) == 1 for v in cw + block_word(p))
    common = sum(2 * n - 1 for n in sizes)
    assert len(P & C) == common
    D = defaultdict(set)
    for a, b in P ^ C:
        D[a].add(b)
        D[b].add(a)
    assert all(1 <= len(n) <= 2 for n in D.values())
    assert {v for v in D if len(D[v]) == 1} == {start, end}
    assert all(len(D[v] & {next(iter(e - {v})) for e in incident[v]}) == 1
               for v in D if v not in (start, end))

    unseen = set(D)
    path = None
    circuits = []
    while unseen:
        stack = [unseen.pop()]
        component = set(stack)
        while stack:
            new = D[stack.pop()] - component
            seen_new = new & unseen
            unseen -= seen_new
            component |= new
            stack.extend(seen_new)
        length = sum(len(D[v]) for v in component) // 2
        if start in component:
            assert end in component and path is None
            path = length
        else:
            assert end not in component and length % 2 == 0
            circuits.append(length)
    assert path is not None and path % 2 == 1
    assert (len(circuits) - len(sizes) + 1) % 2 == 0
    if perm:
        succ_p = dict(zip(perm, perm[1:] + perm[:1]))
        remaining = set(perm)
        count = 0
        while remaining:
            i = next(iter(remaining))
            count += 1
            while i in remaining:
                remaining.remove(i)
                i = succ_p[(i - 1) % len(sizes)]
        assert count == len(circuits) + 1
    assert path - len(P) == len(C) - 2 * common - sum(circuits)
    ordered = all((a + 1) % len(perm) == b for a, b in zip(perm, perm[1:]))
    if ordered:
        expected = [2 * (detours[i] + gaps[perm[i]] + 1)
                    for i in range(len(perm) - 1)]
        assert sorted(circuits) == sorted(expected)
        wrap = 2 * gaps[perm[-1]] + 1
        span = len(C) - wrap
        central = common + sum(2 * d + 1 for d in detours)
        assert path - len(P) == len(C) - span - central
    if verify_shortest:
        directed = defaultdict(set)
        for e in all_edges:
            a, b = sorted(e, key=lambda v: v[1])
            if e not in M:
                a, b = b, a
            directed[a].add(b)
        assert distances(directed, start)[end] == len(P)
        exterior = set(cw + block_word(p))
        shortest_cycle = float("inf")
        for v in exterior:
            dist = distances(directed, v)
            for w in dist.keys() & exterior:
                if v in directed[w]:
                    shortest_cycle = min(shortest_cycle, dist[w] + 1)
        assert shortest_cycle == len(C)
        assert ordered and path >= len(P)
        assert all(x < shortest_cycle and x % 4 == 2 for x in circuits)

    return ordered, bool(circuits), path < len(P), path == len(P)


def theta_pair_test():
    n = 0
    for s in range(1, 21):
        for g in range(max(1, s - 1), 21):
            shared = block_word([(1, 0, j) for j in range(s)])
            left = block_word([(2, 0, j) for j in range(g)])
            right = block_word([(3, 0, j) for j in range(g)])
            c = edges(shared + left, True)
            d = edges(shared + right, True)
            other = edges([shared[-1]] + left + [shared[0]]
                          + list(reversed(right)) + [shared[-1]])
            assert c ^ d == other
            assert len(c & d) == 2 * s - 1 and len(c) == len(d)
            assert len(c) >= 2 * len(c & d) and len(other) >= len(c)
            assert len(other) % 4 == 2
            n += 1
    return n


def main():
    rng = Random(20261213)
    n = ordered = detached = shorter = equal = 0
    for k in range(1, 8):
        for perm in permutations(range(k)):
            for _ in range(3):
                result = check([rng.randrange(1, 5) for i in range(k)],
                               [rng.randrange(1, 6) for i in range(k)],
                               perm, [rng.randrange(1, 8) for i in range(k - 1)],
                               [rng.randrange(4), rng.randrange(4)])
                n += 1
                a, b, c, d = result
                ordered += a
                detached += b
                shorter += c
                equal += d
    replay = 0
    for k in range(1, 8):
        for _ in range(20):
            sizes = [rng.randrange(1, 4) for i in range(k)]
            d = [rng.randrange(1, 5) for i in range(k - 1)]
            f = sum(2 * x - 1 for x in sizes) + sum(2 * x + 1 for x in d)
            check(sizes, d + [(f + 1) // 2], tuple(range(k)), d,
                  [1, 1], verify_shortest=True)
            replay += 1
    print(f"{replay} directed-shortest fixed-matching fixtures, {theta_pair_test()} physical theta pairs")
    assert ordered and detached and shorter and equal
    print(f"{n} cycle flips, {ordered} ordered, {detached} with detached cycles, "
          f"{shorter} shortening, {equal} length preserving")


if __name__ == "__main__":
    main()
