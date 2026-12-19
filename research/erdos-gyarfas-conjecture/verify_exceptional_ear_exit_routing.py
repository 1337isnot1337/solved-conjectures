#!/usr/bin/env python3
"""Check the exceptional eleven-ear completion through a bounded route budget."""

from collections import defaultdict
from itertools import combinations, permutations

LEFT = ("4", "U1", "V1", "V3", "V5")
RIGHT = ("-1", "U0", "V0", "V2", "V4")
MACRO = [(str(i), str(i + 1), 1) for i in range(-2, 5)]


def segment(a, b, size, label):
    sites = [str(a)] + [f"{label}{i}" for i in range(size - 1)] + [str(b)]
    MACRO.extend((a, b, 1) for a, b in zip(sites, sites[1:]))


segment(0, 3, 3, "A")
segment(2, 5, 3, "B")
segment(-2, "A0", 3, "U")
segment("A1", 1, 7, "V")


def is_dyadic(k):
    return k >= 4 and not (k & (k - 1))


def paths(start, end, edges):
    adj = defaultdict(list)
    for a, b, w in edges:
        adj[a].append((b, w))
        adj[b].append((a, w))

    def visit(a, seen, dist):
        if a == end:
            yield dist
        else:
            for b, w in adj[a]:
                if b not in seen:
                    yield from visit(b, seen | {b}, dist + w)

    return visit(start, {start}, 0)


def ledger(limit):
    legal = {}
    for a in LEFT:
        for b in RIGHT:
            returns = set(paths(a, b, MACRO))
            legal[a, b] = tuple(k for k in range(1, limit + 1, 2)
                                if not (k == 1 and 1 in returns)
                                and not any(is_dyadic(k + d) for d in returns))
    losses = {0}
    for k in range(2, limit + 1, 2):
        if any(k - d in losses for d in range(6, k + 1, 2) if not is_dyadic(d)):
            losses.add(k)

    def disjoint(a, b, s, c, d, t):
        return s == 1 or t == 1 or not any(
            s + t - x - y in losses for x in legal[a, d] for y in legal[c, b]
            if x >= 3 and y >= 3)

    counts = defaultdict(int)
    survivors = defaultdict(list)
    for perm in permutations(RIGHT):
        options = [legal[a, b] for a, b in zip(LEFT, perm)]
        minima = [sum(x[0] for x in options[i:]) for i in range(6)]

        def assignments(i, left, weights):
            if i == 5:
                yield weights
            else:
                for k in options[i]:
                    if k + minima[i + 1] > left:
                        break
                    yield from assignments(i + 1, left - k, (*weights, k))

        for weights in assignments(0, limit, ()):
            total = sum(weights)
            counts[total] += 1
            arcs = tuple(zip(LEFT, perm, weights))
            sep = {(i, j) for i, j in combinations(range(5), 2)
                   if disjoint(*arcs[i], *arcs[j])}
            blocked = False
            for size in range(2, 6):
                for group in combinations(range(5), size):
                    if not all(pair in sep for pair in combinations(group, 2)):
                        continue
                    first, *rest = [arcs[i] for i in group]
                    a, b, s = first
                    if any(is_dyadic(s + d) for d in paths(a, b, MACRO + rest)):
                        blocked = True
                        break
                if blocked:
                    break
            if not blocked:
                survivors[total].append((perm, weights))
    return counts, survivors


if __name__ == "__main__":
    counts, survivors = ledger(35)
    assert dict(sorted(counts.items())) == {25: 4, 27: 2, 29: 20, 31: 23, 33: 66, 35: 90}
    assert not any(survivors[t] for t in counts if t < 35)
    assert len(survivors[35]) == 5
    for total in sorted(counts):
        good = survivors[total]
        print(total, counts[total], len(good), good[:2])
