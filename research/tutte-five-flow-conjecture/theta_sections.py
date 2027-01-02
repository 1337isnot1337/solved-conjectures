#!/usr/bin/env python3
"""Replay the existing disjoint witnesses against labeled theta fragments.

Scope: two branch vertices joined by three paths, with six distinct
subdivision vertices each carrying one labeled port. Extra degree-two
vertices without ports do not change the support or count.
"""

from collections import Counter
from itertools import permutations, product

from verify import witness


def allowed_mask(trace, path):
    total = 0
    forbidden = {0}
    for i in path:
        total = (total + trace[i]) % 5
        forbidden.add((-total) % 5)
    return sum(1 << x for x in range(5) if x not in forbidden)


def combine(a, b, c):
    return sum(1 for x in range(1, 5) if a >> x & 1
               for y in range(1, 5) if b >> y & 1
               if c >> ((-x-y) % 5) & 1)


def direct_census(paths):
    """Independent edge-state enumeration, without the path formula."""
    edges = []
    for path in paths:
        chain = (0, *(2+i for i in path), 1)
        edges.extend(zip(chain, chain[1:]))
    assert len(edges) == 9
    result = Counter()
    for values in product(range(1, 5), repeat=9):
        d = [0] * 8
        for (u, v), x in zip(edges, values):
            d[u] += x
            d[v] -= x
        if d[0] % 5 or d[1] % 5:
            continue
        trace = tuple(x % 5 for x in d[2:])
        if trace[0] == 1 and all(trace):
            result[trace] += 1
    return result


def main():
    traces = [(1, *tail) for tail in product(range(1, 5), repeat=5)
              if (1 + sum(tail)) % 5 == 0]
    f, g = witness(traces)
    masks = {path: [allowed_mask(s, path) for s in traces]
             for length in range(7) for path in permutations(range(6), length)}
    table = {(a, b, c): combine(a, b, c)
             for a, b, c in product(range(32), repeat=3)}
    seen = set()
    minima = [10**9, 10**9]
    winners = [None, None]
    for order in permutations(range(6)):
        for a in range(7):
            for b in range(a, 7-a):
                c = 6-a-b
                if c < b:
                    continue
                paths = (order[:a], order[a:a+b], order[a+b:])
                canonical = min(tuple(sorted(paths)),
                                tuple(sorted(tuple(reversed(p)) for p in paths)))
                if canonical in seen:
                    continue
                seen.add(canonical)
                counts = [table[x, y, z] for x, y, z in
                          zip(*(masks[p] for p in paths))]
                assert any(counts)
                for i, values in enumerate((f, g)):
                    overlap = sum(x*y for x, y in zip(values, counts))
                    if overlap < minima[i]:
                        minima[i], winners[i] = overlap, paths
    assert len(seen) == 1860
    assert minima == [120, 1128]
    for paths in winners:
        direct = direct_census(paths)
        counts = [table[x, y, z] for x, y, z in zip(*(masks[p] for p in paths))]
        assert all(direct[s] == count for s, count in zip(traces, counts))
    print('1860 labeled theta fragments; exact minimum pairings:', minima)
    print('Minimizers:', winners)
    print('Both minimizers independently replayed over all 4^9 internal edge assignments.')


if __name__ == '__main__':
    main()
