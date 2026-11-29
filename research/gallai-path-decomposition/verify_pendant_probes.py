#!/usr/bin/env python3
"""Compare pendant and wedge formulas with direct exact path covers."""
from functools import cache
from itertools import combinations, product
from random import Random

from verify_treewidth_dp import direct


def profiles(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    paths = {}

    def walk(start, v, visited, mask):
        if mask:
            paths[mask] = start, v
        for w, i in adj[v]:
            if w not in visited:
                walk(start, w, visited | {w}, mask | (1 << i))

    for v in range(n):
        walk(v, v, {v}, 0)
    anchor = [[p for p in paths if p & (1 << i)]
              for i in range(len(edges))]

    @cache
    def cover(mask):
        if not mask:
            return {(0, (0,) * n)}
        out = set()
        for p in anchor[(mask & -mask).bit_length() - 1]:
            if p & mask == p:
                a, b = paths[p]
                for k, ends in cover(mask ^ p):
                    ends = tuple(e + (v == a or v == b)
                                 for v, e in enumerate(ends))
                    out.add((k + 1, ends))
        return out

    return cover((1 << len(edges)) - 1)


def augment(n, edges, ts):
    augmented = list(edges)
    for v, t in enumerate(ts):
        for _ in range(t):
            augmented.append((v, n))
            n += 1
    return augmented


def wedge(n, edges, root, r):
    out = []
    current = 1
    for _ in range(r):
        rename = {root: 0}
        for v in range(n):
            if v != root:
                rename[v] = current
                current += 1
        out.extend((rename[u], rename[v]) for u, v in edges)
    return out


def main():
    rng = Random(5831)
    checks = [0, 0, 0]
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        masks = range(1 << len(possible)) if n <= 4 else rng.sample(range(1024), 80)
        for mask in masks:
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            table = profiles(n, edges)
            samples = product(range(2), repeat=n) if n <= 4 else [
                tuple(rng.randrange(3) for _ in range(n)) for _ in range(5)]
            for ts in samples:
                value = min(k + sum((max(0, t - e) + 1) // 2
                                    for t, e in zip(ts, ends))
                            for k, ends in table)
                assert direct(augment(n, edges, ts))[0] == value, (edges, ts)
                checks[0] += 1
            for v in range(n):
                k = min(k for k, _ in table) + rng.randrange(2)
                c = min(2 * p - es[v] for p, es in table if p <= k)
                t = 2 * k - c
                def index(z):
                    return tuple(z if u == v else 0 for u in range(n))
                assert direct(augment(n, edges, index(t)))[0] <= k
                assert direct(augment(n, edges, index(t + 1)))[0] > k
                checks[1] += 1
                for r in (2, 3):
                    if r * len(edges) <= 11:
                        c0 = min(2 * p - es[v] for p, es in table)
                        assert direct(wedge(n, edges, v, r))[0] == (r * c0 + 1) // 2
                        checks[2] += 1
    print(f"{checks[0]} multi-probe, {checks[1]} budget-threshold, "
          f"and {checks[2]} repeated-root fixtures passed")


if __name__ == "__main__":
    main()
