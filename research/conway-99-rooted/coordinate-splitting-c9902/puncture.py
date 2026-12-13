"""Test all rows emitted by puncture.cpp. No nonstandard packages."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import sys

EDGES = [p for p in combinations(range(14), 2) if p[0]//2 != p[1]//2]


def fits_star(options, need):
    """Can one subset per site attain the required counts on a fixed star?"""
    lists = sorted(options, key=len)

    @lru_cache(None)
    def visit(row, left):
        if row == 12:
            return not any(left)
        for subset in lists[row]:
            if all(left[i] for i in subset):
                nxt = tuple(v - (i in subset) for i, v in enumerate(left))
                if visit(row+1, nxt):
                    return True
        return False

    return visit(0, tuple(need))


def possible(g, weights):
    h = len(g)
    s = sum(weights)
    z = dict(zip(g, weights))
    n = [sum(w for e, w in z.items() if i in e) for i in range(14)]
    r = [(3*v+n[i ^ 1]-s) % 7 for i, v in enumerate(n)]
    target = {(i, j): (3*z.get((i, j), 0)-r[i]-r[j]) % 7 for i, j in EDGES}

    # The label e can have at most 2-[i in e] outer neighbors in star i.
    masks = [[] for _ in range(7)]
    for k in range(h+1):
        for indices in combinations(range(h), k):
            degree = Counter(i for a in indices for i in g[a])
            if max(degree.values(), default=0) <= 2:
                residue = sum(weights[a] for a in indices) % 7
                masks[residue].append((frozenset(indices), degree))
    allowed = {e: [m for m, d in masks[target[e]]
                   if all(d[i] <= 1 for i in e) and all(g[a] != e for a in m)]
               for e in EDGES}
    if not all(allowed.values()):
        return False

    rows = []

    def compatible(e, m):
        # Common neighbors already visible in Y or on the support.
        return all(len(m & v) + len(set(e) & set(g[i])) <= 2 - (i in m)
                   for i, v in enumerate(rows))

    def extend():
        quota = {(i, j): 2 - (j in rows[i]) - len(set(g[i]) & set(g[j]))
                 - len(rows[i] & rows[j]) for i, j in combinations(range(h), 2)}
        slots = 12*h - sum(map(len, rows))
        occupied = sum(bool(t) for e, t in target.items() if e not in z)
        if 2*sum(quota.values()) > h*(slots - occupied):
            return False

        candidates = {e: [rows[i]] for i, e in enumerate(g)}
        for e in EDGES:
            if e in z:
                continue
            candidates[e] = [m for m in allowed[e] if compatible(e, m)
                             and all(quota[p] for p in combinations(sorted(m), 2))]
            if not candidates[e]:
                return False
        for i in range(14):
            need = [2 - (i in e) - ((i ^ 1) in e) for e in g]
            if not fits_star([candidates[e] for e in EDGES if i in e], need):
                return False
        return True

    def choose(i):
        if i == h:
            return extend()
        for m in allowed[g[i]]:
            if not all((j in m) == (i in v) for j, v in enumerate(rows)):
                continue
            if not compatible(g[i], m):
                continue
            rows.append(m)
            found = choose(i+1)
            rows.pop()
            if found:
                return True
        return False

    return choose(0)


def check(lines):
    counts = Counter()
    passed = []
    for line in lines:
        g = [(ord(i)-65, ord(j)-65) for i, j, w in line.split()]
        weights = [int(w) for i, j, w in line.split()]
        assert all(e in EDGES for e in g) and len(set(g)) == len(g)
        counts[len(g)] += 1
        if possible(g, weights):
            passed.append((g, weights))
    print("Input by weight", counts)
    print("Survivors", passed)
    assert counts == {4: 4, 6: 49, 7: 1687}
    assert passed == [([(0, 2), (0, 3), (1, 2), (1, 3)], [1, 1, 1, 1])]


if __name__ == "__main__":
    check(sys.stdin)
