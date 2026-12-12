#!/usr/bin/env python3
"""Exact point-parity test for paired integral labels in JOINT.md."""

from collections import Counter
from itertools import combinations, product


def marginals():
    # p(p+1) costs 2,6,12 on 1,2,3. q(q-1) costs 2,2,6,12 on -1,2,3,4.
    for a, b in product(range(3), range(2)):
        c = 6 - 3*a - 6*b
        if c < 0:
            continue
        neg = 11 + c + 2*a + 3*b
        p = {2: a, 3: b, 1: c, -1: neg, 0: 99 - a - b - c - neg}
        for i, j, k in product(range(7), range(3), range(2)):
            m = 6 - i - 3*j - 6*k
            if m < 0:
                continue
            n = 18 + m - 2*i - 3*j - 4*k
            q = {-1: m, 1: n, 2: i, 3: j, 4: k, 0: 99 - m - n - i - j - k}
            yield [(s, t) for s, t in p.items() if t], {s: t for s, t in q.items() if t}


def tables(p, q, weight, cross=-2):
    """Fill one p-row at a time, leaving p=0 for last."""
    if weight < abs(sum(n for s, n in p if s % 2) - sum(q[t] for t in q if t % 2)):
        return
    s, count = p[0]
    if s == 0:
        if cross == 0 and weight == sum(q[t] for t in q if t % 2):
            yield tuple((0, t, q[t]) for t in q if q[t])
        return
    # Allocate the nonzero q columns. The zero column takes the remainder.
    cols = [t for t in q if t]
    for row in product(*(range(min(count, q[t]) + 1) for t in cols)):
        rest = count - sum(row)
        if not 0 <= rest <= q[0]:
            continue
        filled = dict(zip(cols, row))
        filled[0] = rest
        entries = tuple((s, t, n) for t, n in filled.items() if n)
        cost = sum(s*t*n for _, t, n in entries)
        odd = sum(n for _, t, n in entries if (s+t) % 2)
        left = {t: q[t] - filled[t] for t in q}
        for tail in tables(p[1:], left, weight-odd, cross-cost):
            yield entries + tail


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def neighborhoods(cells):
    """Neighbor counts by cell, eliminating three unknowns exactly."""
    p, q, n = zip(*cells)
    z = next(i for i in range(len(n)) if p[i] == q[i] == 0)
    # The two labels are linearly independent. Choose two large cells.
    def det(a, b):
        return p[a]*q[b] - p[b]*q[a]

    a, b = max((ij for ij in combinations(range(len(n)), 2) if det(*ij)),
               key=lambda ij: n[ij[0]]*n[ij[1]])
    h = det(a, b)
    bounds = [0 if i in (a, b, z) else min(14, t) for i, t in enumerate(n)]
    rows = [[] for _ in cells]
    for d in product(*(range(t+1) for t in bounds)):
        if sum(d) > 14:
            continue
        u, v = dot(p, d), dot(q, d)
        for i in range(len(n)):
            x, y = -4*p[i]-2-u, 3*q[i]+2-v
            da, ra = divmod(x*q[b]-y*p[b], h)
            db, rb = divmod(y*p[a]-x*q[a], h)
            dz = 14 - sum(d) - da - db
            if ra or rb or not (0 <= da <= n[a] and 0 <= db <= n[b] and 0 <= dz <= n[z]):
                continue
            profile = list(d)
            profile[a], profile[b], profile[z] = da, db, dz
            if profile[i] < n[i]:
                rows[i].append(tuple(profile))
    return rows


def screen(cells):
    rows = neighborhoods(cells)
    if not all(rows):
        return "neighbors"
    n = [t for _, _, t in cells]
    indices = range(len(n))

    def augment(d):
        return (*d, sum(d[i] for i in indices if cells[i][0]+cells[i][1]))

    while True:
        size = sum(map(len, rows))
        low = [tuple(map(min, zip(*r))) for r in rows]
        high = [tuple(map(max, zip(*r))) for r in rows]
        for i in indices:
            # Count both orientations of the same set of edges.
            rows[i] = [d for d in rows[i] if all(
                (d[j] == 0 or high[j][i] > 0)
                and d[j] + (n[i]-1)*low[i][j] <= n[j]*high[j][i]
                and d[j] + (n[i]-1)*high[i][j] >= n[j]*low[j][i]
                for j in indices)]
            if not rows[i]:
                return "edges"
        for i in indices:
            # For a neighbor in cell j, require at least one neighbor in i.
            bounds = []
            impossible = []
            for j, r in enumerate(rows):
                choices = [augment(d) for d in r if d[i]]
                if choices:
                    bounds.append([(min(v), max(v)) for v in zip(*choices)])
                else:
                    impossible.append(j)
                    bounds.append([(0, 0)] * (len(n)+1))
            targets = [tuple(zip(*pairs)) for pairs in zip(*bounds)]
            kept = []
            for d in rows[i]:
                if any(d[j] for j in impossible):
                    continue
                counts = augment([2*n[a] + 12*(i == a) - d[a] for a in indices])
                if all(dot(d, lo) <= t <= dot(d, hi)
                       for t, (lo, hi) in zip(counts, targets)):
                    kept.append(d)
            rows[i] = kept
            if not kept:
                return "two walks"
        if size == sum(map(len, rows)):
            return "survives"


def check(weight, expected):
    counts = Counter()
    survivors = []
    for p, q in marginals():
        for cells in tables(p, q, weight):
            outcome = screen(cells)
            counts[outcome] += 1
            if outcome == "survives":
                survivors.append(sorted(cells))
    print(weight, sum(counts.values()), dict(counts), flush=True)
    if survivors != expected:
        raise AssertionError(survivors)


if __name__ == "__main__":
    check(1, [[(-1, 1, 14), (0, 0, 84), (3, 4, 1)]])
    check(5, [])
    check(9, [])
