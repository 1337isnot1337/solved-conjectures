"""Check the singleton-factor path constructions of TRACEABLE_JOINS.md."""
import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_universal import check, comparability_number, gp


def cases():
    # P has vertices 0,...,m-1 and Q has m,...,n-1 in path order.
    # Test the local adjacency conditions used in the proof. We do not require
    # H to be nontraceable or P to be longest among two-path covers.
    for n in range(4, 8):
        for m in range(max(3, (n+1)//2), n):
            fixed = {(i, i+1) for i in range(n-1) if i != m-1}
            extra = [(i, j) for i, j in combinations(range(n), 2)
                     if (i, j) not in fixed and not (i in (0, m-1) and j >= m)]
            for mask in range(1 << len(extra)):
                edges = fixed | {e for i, e in enumerate(extra) if mask >> i & 1}
                cross = {i for i, j in edges if i < m <= j}
                if cross and all((0, i+1) not in edges for i in cross):
                    yield n, m, edges
    # A residual five-cycle has comparability number four.
    yield 10, 5, {(i, i+1) for i in range(9) if i != 4} | {(2, 5), (5, 9)}


def maximum_on_suffix(start, n, edges):
    pairs = [(i, j) for i, j in edges if i >= start]
    adj = [set() for _ in range(start, n)]
    for i, j in pairs:
        adj[i-start].add(j-start)
        adj[j-start].add(i-start)
    value = comparability_number(adj)
    for bits in product((0, 1), repeat=len(pairs)):
        arcs = [(j, i) if bit else (i, j) for (i, j), bit in zip(pairs, bits)]
        if gp(n-start, [(i-start, j-start) for i, j in arcs]) == value:
            return value, arcs
    raise ValueError((start, n, pairs))


def verify(n, m, edges):
    chord = any((0, j) in edges for j in range(2, m))
    pairs = edges | {(i, n) for i in range(n)}
    restored = 0
    for cut in range(m, n+1):
        # The universal vertex n follows the prefix of Q in the full core.
        core = list(range(m, cut)) + [n] + list(range(m))
        pos = {v: i for i, v in enumerate(core)}
        c, suffix = maximum_on_suffix(cut, n, edges)
        target = 2+c
        arcs = set(suffix)
        for i, j in pairs:
            if i in pos and j in pos:
                forward = pos[j] == pos[i]+1 or pos[i] > pos[j]+1
            elif i in pos or j in pos:
                forward = i in pos
            else:
                continue
            arcs.add((i, j) if forward else (j, i))
        full = gp(n+1, arcs)
        check(full <= target, edges, cut, full)
        if chord or cut == n:
            check(full == target, edges, cut, full)
        else:
            check({(n, 0), (1, n)} <= arcs, edges, cut)
            short = gp(n+1, (arcs - {(n, 0), (1, n)}) | {(0, n), (n, 1)})
            check(short in (target, target+1), edges, cut, short)
            if short == target+1:
                check(full == target, edges, cut, full, short)
                restored += 1
    return n-m+1, 0 if chord else n-m, restored


if __name__ == "__main__":
    count = cores = leaves = restorations = 0
    for case in cases():
        full, short, restored = verify(*case)
        count += 1
        cores += full
        leaves += short
        restorations += restored
    check((count, cores, leaves, restorations) == (5627, 12883, 2900, 939),
          count, cores, leaves, restorations)
    print("path and graph cases, full cores, shortened cores, restorations",
          count, cores, leaves, restorations)
