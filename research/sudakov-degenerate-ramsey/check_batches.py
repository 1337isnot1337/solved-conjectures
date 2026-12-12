"""Exact tests for adaptive trials, uniform neutralizations and occupancy."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


# A four-vertex path. Middle vertices are in the same part with overlapping
# trial positions. Palettes on edges between parts must be disjoint.
parts = ((0,), (1, 2), (3,))
slots = ({0, 2, 4}, {1, 3, 5}, {0, 1, 5}, {2, 3, 4})
edges = ({1}, {0, 2}, {1, 3}, {2})
clique = set(range(6))
host = set(range(8))
neighbours = [clique - {i} for i in range(6)] + [set(), set()]
for a, b in [(6, 0), (6, 2), (6, 4), (6, 7), (7, 0), (7, 1), (7, 5)]:
    neighbours[a].add(b)
    neighbours[b].add(a)
test_set = {0, 3, 7}


def candidate(v, step, previous):
    required = clique - (slots[v] & set(range(step+1)))
    return host.intersection(*(neighbours[i] for i in required | set(previous)))


def replay(x):
    # Test adaptive scheduling with thresholds 2 and 4. The numerical
    # weights here are chosen for coverage, not the asymptotic constants.
    law = {}
    order = []
    fallback = False
    witnesses = 0
    for part in parts:
        lists = {v: [x[u] for u in sorted(edges[v] & set(order))] for v in part}
        weight = {v: 2 if not lists[v] else 1 + (sum(lists[v])//2) % 2 for v in part}
        if 2 in part:
            weight[2] = 1 + (x[0] == 2)
        for step in range(6):
            chosen = {}
            for v in part:
                if v in order or step not in slots[v]:
                    continue
                pool = candidate(v, step, lists[v])
                if not fallback and all(x[u] in law[u][0] for u in order):
                    if step not in pool:
                        raise AssertionError((x, step, order, v))
                    witnesses += 1
                if len(pool)*weight[v] >= 4 and not (edges[v] & chosen.keys()):
                    chosen[v] = pool
            for v, pool in chosen.items():
                free = pool - {x[u] for u in order}
                if 2*len(free) < len(pool):
                    fallback = True
                    free = host
                law[v] = free, weight[v]
                order.append(v)
                for u in (edges[v] & set(part)) - set(order):
                    lists[u].append(x[v])
        for v in part:
            if v not in order:
                fallback = True
                law[v] = host, weight[v]
                order.append(v)
    return tuple(order), law, fallback, witnesses


def check():
    paths = {x: replay(x) for x in product(host, repeat=4)}
    laws = []
    for mask in range(16):
        den = {}
        occupancy = 0
        for x, (order, law, _, _) in paths.items():
            pools = [host if mask >> v & 1 else law[v][0] for v in order]
            if any(x[v] not in pool for v, pool in zip(order, pools)):
                continue
            den[x] = prod(map(len, pools))
            # E[2^hits / product(1 + conditional hit probability)] = 1.
            hits = sum(a in test_set for a in x)
            occupancy += Q(2**hits, prod(len(p)+len(p & test_set) for p in pools))
        if sum(Q(1, k) for k in den.values()) != 1 or occupancy != 1:
            raise AssertionError((mask, occupancy))
        laws.append(den)
    comparisons = 0
    for mask, law in enumerate(laws):
        for r in (1, 2):
            for cells in combinations(range(4), r):
                if any(mask >> v & 1 for v in cells):
                    continue
                new = laws[mask | sum(1 << v for v in cells)]
                marginal = Counter()
                for x, den in new.items():
                    marginal[tuple(x[v] for v in cells)] += Q(1, den)
                if len(marginal) != 8**r or set(marginal.values()) != {Q(1, 8**r)}:
                    raise AssertionError((mask, cells))
                for x, den in law.items():
                    factor = prod(4*paths[x][1][v][1] for v in cells)
                    if new[x] > den*factor:
                        raise AssertionError((mask, cells, x))
                    comparisons += 1
    ordinary = [paths[x] for x in laws[0]]
    orders = len({p[0] for p in ordinary})
    fallbacks = sum(p[2] for p in ordinary)
    if orders < 2 or not 0 < fallbacks < len(ordinary):
        raise AssertionError((orders, fallbacks, len(ordinary)))
    print(f'{orders} orders, {fallbacks} fallbacks among {len(ordinary)} ordinary paths')
    print(f'{sum(p[3] for p in ordinary)} witness tests on ordinary paths')
    print(f'{len(laws)} occupancy identities, {comparisons} likelihood comparisons')


if __name__ == '__main__':
    check()
