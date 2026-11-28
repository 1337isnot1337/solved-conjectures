#!/usr/bin/env python3
"""Check rational LP optima, template lifts, and small exact global partitions."""
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product

from scipy.optimize import linprog

from verify_treewidth_dp import direct


def local_profiles(n, edges, marks, types):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    by_edge = [dict() for _ in edges]

    def dfs(path, mask):
        v = path[-1]
        if mask:
            typ = tuple(sorted(x for x in (path[0], v) if x in marks))
            for i, d in enumerate(by_edge):
                if mask >> i & 1:
                    d[mask] = (types.index(typ), path)
            if v in marks:
                return
        for w, i in adj[v]:
            if w not in path:
                dfs(path + (w,), mask | (1 << i))

    for v in range(n):
        dfs((v,), 0)
    zero = (0,) * len(types)

    @cache
    def solve(mask):
        if not mask:
            return {zero: ()}
        pivot = (mask & -mask).bit_length() - 1
        ans = {}
        for piece, (typ, path) in by_edge[pivot].items():
            if piece & mask == piece:
                for profile, witness in solve(mask ^ piece).items():
                    updated = list(profile)
                    updated[typ] += 1
                    ans[tuple(updated)] = witness + ((typ, path),)
        return ans

    return solve((1 << len(edges)) - 1)


def all_patterns(marks, types):
    pats = [((), ((),))]
    for k in range(1, len(marks) + 1):
        for seq in permutations(sorted(marks), k):
            core = tuple(zip(seq, seq[1:]))
            for l, r in product(range(2), repeat=2):
                slots = ((seq[:1],) if l else ()) + core + ((seq[-1:],) if r else ())
                if slots:
                    pats.append((seq, slots))
    table = {}
    for seq, slots in pats:
        normalized = [(types.index(tuple(sorted(slot))), slot) for slot in slots]
        counts = tuple(sum(j == i for j, _ in normalized) for i in range(len(types)))
        table[counts] = (seq, normalized)
    return table


def joined_maps(n, marks, r):
    next_id = n
    for i in range(r):
        ids = list(range(n))
        if i:
            for v in range(n):
                if v not in marks:
                    ids[v], next_id = next_id, next_id + 1
        yield ids


def edge_set(path):
    return {tuple(sorted(e)) for e in zip(path, path[1:])}


def host(n, edges, marks, r):
    return {tuple(sorted((ids[u], ids[v])))
            for ids in joined_maps(n, marks, r) for u, v in edges}


def check(n, edges, marks):
    sub = tuple(uv for uv in edges if not set(uv) <= marks)
    shared = set(edges) - set(sub)
    types = [(), *((i,) for i in sorted(marks)), *combinations(sorted(marks), 2)]
    local = local_profiles(n, sub, marks, types)
    patt = all_patterns(marks, types)
    cols = [(1, *b) for b in local] + [(0, *(-v for v in b)) for b in patt]
    cost = [0] * len(local) + [1] * len(patt)
    mat = list(zip(*cols))
    rhs = [1] + [0] * len(types)
    lp = linprog(cost, A_eq=mat, b_eq=rhs, method="highs")
    assert lp.success
    conv = lambda arr: [Fraction(float(x)).limit_denominator(10000) for x in arr]
    x, dual = conv(lp.x), conv(lp.eqlin.marginals)
    dot = lambda a, b: sum(u*v for u, v in zip(a, b))
    assert all(v >= 0 for v in x)
    assert [dot(row, x) for row in mat] == rhs
    assert all(dot(col, dual) <= c for col, c in zip(cols, cost))
    opt = dot(x, cost)
    assert opt == dual[0]

    from math import lcm
    d = lcm(*(v.denominator for v in x))
    pieces = [[] for _ in types]
    base = 0
    for val, witness in zip(x, local.values()):
        for _ in range(int(d*val)):
            for typ, path in witness:
                pieces[typ].append((base, path))
            base += 1
    assert base == d
    L = len(marks) + 1
    maps = list(joined_maps(n, marks, d*L))
    used = set()
    paths = 0
    for val, (seq, slots) in zip(x[len(local):], patt.values()):
        for _ in range(int(d*val)):
            assigned = [(pieces[t].pop(), slot) for t, slot in slots]
            for i in range(L):
                out = []
                for j, ((b, path), slot) in enumerate(assigned):
                    if slot:
                        if len(slot) == 2:
                            first = slot[0]
                        else:
                            first = slot[0] if j else None
                        if first is None:
                            if path[-1] != slot[0]:
                                path = path[::-1]
                        elif path[0] != first:
                            path = path[::-1]
                    m = maps[(i+j)%L*d + b]
                    lifted = [m[v] for v in path]
                    if out:
                        assert out[-1] == lifted[0]
                    out.extend(lifted if not out else lifted[1:])
                assert len(out) >= 2 and len(set(out)) == len(out)
                es = edge_set(out)
                assert not used & es
                used |= es
                paths += 1
    assert not any(pieces)
    assert used == host(n, sub, marks, d*L)
    assert paths == d*L*opt
    exact = 0
    for r in range(1, 4):
        big = host(n, edges, marks, r)
        if len(big) <= 10:
            value = direct(sorted(big))[0] if big else 0
            assert value >= r*opt - len(shared)
            exact += 1
    for r in (7, 11, 23):
        check_rounding(n, marks, sub, shared, local, patt, x, opt, r)
    return opt, exact


def check_rounding(n, marks, sub, shared, local, patt, x, optimum, r):
    """One explicit rounding/matching witness, at a non-divisible copy count."""
    from collections import Counter
    from random import Random
    rng = Random(r + len(sub))
    D = len(next(iter(local)))
    s = len(marks)
    m = len(sub)
    mats = list(joined_maps(n, marks, r))
    bins = [[] for _ in range(D)]
    seed = next(iter(local.values()))
    witnesses = [w for a, w in zip(x, local.values()) for _ in range(int(r*a))]
    witnesses += [seed] * (r - len(witnesses))
    for i, w in enumerate(witnesses):
        for t, v in w:
            bins[t].append((i, v))
    planned = [slot for a, (_, slot) in zip(x[len(local):], patt.values())
               for _ in range(int(r*a))]
    want = Counter(t for p in planned for t, _ in p)
    K = sum(a > 0 for a in x[:len(local)])
    J = sum(a > 0 for a in x[len(local):])
    assert K + J <= D + 1
    dropped = 0
    while bad_types := [t for t in want if want[t] > len(bins[t])]:
        i = next(i for i, pat in enumerate(planned)
                 if any(t == bad_types[0] for t, _ in pat))
        want.subtract(t for t, _ in planned.pop(i))
        dropped += 1
    assert dropped <= K*m
    unused = sum(map(len, bins)) - sum(want.values())
    assert unused <= K*(s+2)*m + J*(s+1)
    for b in bins:
        rng.shuffle(b)
    output = list(shared)
    conflicts = 0
    for slots in planned:
        parts = [(bins[t].pop(), slot) for t, slot in slots]
        copies = [i for (i, _), _ in parts]
        if len(set(copies)) != len(copies):
            conflicts += 1
            output.extend(tuple(mats[i][v] for v in path) for (i, path), _ in parts)
            continue
        out = []
        for j, ((i, path), slot) in enumerate(parts):
            if slot and (path[0] != slot[0] if len(slot) == 2 or j
                         else path[-1] != slot[0]):
                path = path[::-1]
            lifted = [mats[i][v] for v in path]
            if out:
                assert out[-1] == lifted[0]
            out.extend(lifted if not out else lifted[1:])
        output.append(tuple(out))
    output.extend(tuple(mats[i][v] for v in path) for b in bins for i, path in b)
    assert conflicts <= 2*m*s*D
    assert all(len(p) >= 2 and len(set(p)) == len(p) for p in output)
    e = [edge_set(p) for p in output]
    assert sum(map(len, e)) == len(set().union(*e))
    assert set().union(*e) == host(n, tuple(sub) + tuple(shared), marks, r)
    assert len(output) <= r*optimum + (D+1)*((s+2)*m+s+1) + 2*m*s*s*D + len(shared)


def main():
    assert check(3, ((0, 2), (1, 2)), {0, 1})[0] == Fraction(1, 2)
    # A new mark can decrease the rate by more than half, or increase it.
    tail = ((0, 4), (1, 2), (1, 3), (1, 4), (2, 3))
    assert check(5, tail, {4})[0] == 2
    assert check(5, tail, {2, 4})[0] == 1
    path = ((0, 1), (0, 3), (2, 3))
    assert check(4, path, {2})[0] == Fraction(1, 2)
    assert check(4, path, {0, 2})[0] == 1
    profiles = comparisons = 0
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for m in range(n-1, len(possible)+1):
            for edges in combinations(possible, m):
                seen = {0}
                for _ in range(n):
                    for u, v in edges:
                        if {u, v} & seen:
                            seen |= {u, v}
                if len(seen) != n:
                    continue
                for s in range(1, min(3, n-1)+1):
                    for marks in combinations(range(n), s):
                        opt, exact = check(n, edges, set(marks))
                        assert 2*opt <= n-s
                        profiles += 1
                        comparisons += exact
    print(f"{profiles} rational LP optima and lifts; {comparisons} exact-cover comparisons")
    print(f"{3*(profiles+5)} explicit rounded covers of arbitrary copy counts")


if __name__ == "__main__":
    main()
