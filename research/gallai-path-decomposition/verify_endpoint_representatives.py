#!/usr/bin/env python3
"""Compare a Hall-deficiency DP with a direct marked exact cover."""
from functools import cache
from itertools import combinations
from random import Random

from verify_treewidth_dp import direct


def enumerate_paths(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    paths = {}

    def dfs(root, tail, used, mask):
        if mask:
            paths[mask] = (1 << root) | (1 << tail), used
        for w, i in adj[tail]:
            if not used >> w & 1:
                dfs(root, w, used | (1 << w), mask | (1 << i))

    for v in range(n):
        dfs(v, v, 1 << v, 0)
    return paths


def own(n, edges, allowed):
    pp = enumerate_paths(n, edges)
    by_edge = [[(p, ends) for p, (ends, _) in pp.items() if p >> i & 1]
               for i in range(len(edges))]

    @cache
    def best(mask, available):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        value = mask.bit_count()
        for p, ends in by_edge[i]:
            if p & mask != p:
                continue
            rest = mask ^ p
            for v in range(n):
                bit = 1 << v
                if ends & available & bit:
                    value = min(value, best(rest, available ^ bit))
            if value:
                value = min(value, 1 + best(rest, available))
            if not value:
                return 0
        return value

    return best((1 << len(edges)) - 1, sum(1 << u for u in allowed))


def avoid(n, edges, root):
    pp = enumerate_paths(n, edges)
    by_edge = [[(p, int(not (vertices >> root & 1)))
                for p, (_, vertices) in pp.items() if p >> i & 1]
               for i in range(len(edges))]

    @cache
    def best(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        return min(cost + best(mask ^ p) for p, cost in by_edge[i] if p & mask == p)

    return best((1 << len(edges)) - 1)


def check(n, edges, allowed):
    extra = tuple((u, n) for u in sorted(allowed))
    ans = own(n, edges, allowed)
    assert ans == avoid(n + 1, edges + extra, n)
    return ans


def bounded_paths(n, edges):
    """Small exact oracle for Letzter's applicable endpoint-cap theorem."""
    allp = enumerate_paths(n, edges)
    by_edge = [[(p, ends) for p, (ends, _) in allp.items() if p >> i & 1]
               for i in range(len(edges))]

    @cache
    def solve(mask, endpoints):
        if not mask:
            return ()
        i = (mask & -mask).bit_length() - 1
        for p, ends in by_edge[i]:
            if p & mask != p:
                continue
            us = [j for j in range(n) if ends >> j & 1]
            if any(endpoints[j] == 2 for j in us):
                continue
            updated = tuple(e + (j in us) for j, e in enumerate(endpoints))
            tail = solve(mask ^ p, updated)
            if tail is not None:
                return ((p, us),) + tail
        return None

    parts = solve((1 << len(edges)) - 1, (0,) * n)
    assert parts is not None
    adj = [[] for _ in range(n)]
    for i, (_, (u, v)) in enumerate(parts):
        adj[u].append((v, i))
        adj[v].append((u, i))
    unseen = set(range(len(parts)))
    paths = []
    while unseen:
        root = next((u for u in range(n)
                     if len(adj[u]) == 1 and adj[u][0][1] in unseen),
                    parts[min(unseen)][1][0])
        while (move := next(((v, i) for v, i in adj[root] if i in unseen), None)):
            end, idx = move
            unseen.remove(idx)
            mask = parts[idx][0]
            x, pat = root, [root]
            while mask:
                i, y = next((i, u if v == x else v)
                            for i, (u, v) in enumerate(edges)
                            if mask >> i & 1 and x in (u, v))
                mask ^= 1 << i
                pat.append(y)
                x = y
            assert x == end
            paths.append(tuple(pat))
            root = end
    assert len({p[0] for p in paths}) == len({p[-1] for p in paths}) == len(paths)
    return paths


def universal(n, edges, s):
    """Produce the exact finite cover by symmetric profiles and cyclic lift."""
    from itertools import permutations
    P = list(permutations(range(s)))
    base, used = [], set()
    for path in bounded_paths(n, edges):
        base.append((0, *(s+u for u in path), 1))
        used |= {(0, path[0]), (1, path[-1])}
    for v in range(n):
        labels = [j for j in range(s) if (j, v) not in used]
        while len(labels) >= 2:
            base.append((labels.pop(), s+v, labels.pop()))
        if labels:
            base.append((labels.pop(), s+v))

    def ray_count(pieces):
        return sum((p[0] >= s) + (p[-1] >= s) for p in pieces)

    def split(pieces):
        i = next(i for i,p in enumerate(pieces) if p[0] < s and p[-1] < s)
        p = pieces[i]
        return pieces[:i] + [p[:2], p[1:]] + pieces[i+1:]

    while ray_count(base) + 2 <= n:
        base = split(base)
    alt = split(base) if ray_count(base) < n else base
    local = [tuple(tuple(perm[v] if v < s else v for v in p) for p in pp)
             for perm in P for pp in (base, alt)]
    d = len(local)
    buckets = {}
    for i, pp in enumerate(local):
        for p in pp:
            t = tuple(sorted(v for v in (p[0], p[-1]) if v < s))
            buckets.setdefault(t, []).append((i,p))
    L = s + 1
    host = set()
    for copy in range(d*L):
        host.update((s+copy*n+u,s+copy*n+v) for u,v in edges)
        host.update((a,s+copy*n+u) for a in range(s) for u in range(n))
    used = set()
    count = 0
    for perm in P:
        slots = [perm[:1], *zip(perm, perm[1:]), perm[-1:]]
        for _ in range(n):
            pieces = [buckets[tuple(sorted(slot))].pop() for slot in slots]
            for rep in range(L):
                out = []
                for j, ((i,p), slot) in enumerate(zip(pieces,slots)):
                    if p[0] != slot[0] if j else p[-1] != slot[0]:
                        p = p[::-1]
                    c = ((rep+j)%L)*d+i
                    q = tuple(v if v < s else v+c*n for v in p)
                    if out:
                        assert out[-1] == q[0]
                    out.extend(q if not out else q[1:])
                assert len(set(out)) == len(out)
                es = {tuple(sorted(uv)) for uv in zip(out,out[1:])}
                assert not used & es
                used |= es
                count += 1
    assert not any(buckets.values())
    assert used == host and count * 2 == d*L*n


def main():
    count = doubles = 0
    rng = Random(58300)
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = tuple(e for i, e in enumerate(pairs) if bits >> i & 1)
            for m in range(1 << n):
                allowed = {u for u in range(n) if m >> u & 1}
                deficiency = check(n, edges, allowed)
                if m == (1 << n) - 1:
                    other = tuple((u+n+1, v+n+1) for u,v in edges)
                    both = edges + other + tuple((u,n) for u in range(n))
                    both += tuple((n,u+n+1) for u in range(n))
                    if len(both) <= 16:
                        assert direct(both)[0] == n + 2*deficiency
                        doubles += 1
                count += 1
    for _ in range(240):
        n = rng.randrange(5, 9)
        pairs = list(combinations(range(n), 2))
        edges = tuple(sorted(rng.sample(pairs, rng.randint(n-1, min(12, len(pairs))))))
        allowed = {u for u in range(n) if rng.randrange(2)}
        check(n, edges, allowed)
        count += 1
    lifts = 0
    for _ in range(150):
        n = rng.randrange(1, 7)
        edges = tuple(e for e in combinations(range(n), 2) if rng.random() < .5)
        for s in (2, 3, 4):
            universal(n, edges, s)
            lifts += 1
    print(f"{lifts} exact symmetric lifts for universal mark sets")
    print(f"{count} exact Hall-deficiency comparisons; {doubles} exact double cones")


if __name__ == "__main__":
    main()
