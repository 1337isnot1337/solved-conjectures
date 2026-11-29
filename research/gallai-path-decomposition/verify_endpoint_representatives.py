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


def bounded_paths(n, edges, prefer_not_start=frozenset(), forbidden=None, force_zero=False):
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
            if any(endpoints[j] == 2 or force_zero and j == forbidden for j in us):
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
        root = next((u for u in sorted(range(n), key=lambda u: (u == forbidden, u in prefer_not_start, u))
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


def dominating_pair(n, edges, labels):
    both = {u for u, s in enumerate(labels) if len(s) == 2}
    missing = [i for i, s in enumerate(labels) if not s]
    assert len(missing) <= 1
    x = missing[0] if missing else None
    degree_x = sum(x in uv for uv in edges)
    force_zero = x is not None and degree_x % 2 == 0
    paths = bounded_paths(n, edges, both, x, force_zero)
    assert all(p[0] != x for p in paths)
    pred = {p[-1]: p[0] for p in paths}
    succ = {p[0]: p[-1] for p in paths}
    choice = {u: labels[u][0] for u in range(n) if u not in both and labels[u]}
    waiting = set(both)
    while waiting:
        avail = {u for u in waiting if u not in pred or pred[u] in choice}
        if not avail:
            # Each remaining component is a directed cycle within 'both'.
            avail = {min(waiting)}
        for u in avail:
            choice[u] = choice.get(pred.get(u), 0)
        waiting -= avail
    part, used = [], set()
    transits = 0
    for p in paths:
        a = choice[p[0]]
        q = [n+a, *p]
        used.add((p[0], a))
        end = p[-1]
        if end in both:
            assert choice[end] == a
            q.append(n+1-a)
            assert (end, 1-a) not in used
            used.add((end, 1-a))
            transits += 1
        part.append(q)
    for u in range(n):
        if u in both and u not in pred and u not in succ:
            part.append([n, u, n+1])
            assert (u, 0) not in used and (u, 1) not in used
            used.update(((u, 0), (u, 1)))
            transits += 1
        for s in labels[u]:
            if (u, s) not in used:
                part.append([u, n+s])
    assert 2*transits >= len(both)-len(missing)
    # Split to one integer or an equal mixture of two adjacent counts.
    from fractions import Fraction
    z = min(transits, Fraction(n, 2))
    d0, d1 = (sum(v in adj for adj in labels) for v in (0,1))
    assert max(z, Fraction(d0, 2), Fraction(d1, 2),
               Fraction(d0+d1, 2)-z) <= Fraction(n, 2)
    assert all(len(p) >= 2 and len(set(p)) == len(p) for p in part)
    covered = [tuple(sorted(e)) for p in part for e in zip(p,p[1:])]
    want = set(edges) | {(u,n+s) for u in range(n) for s in labels[u]}
    assert len(covered) == len(want) and set(covered) == want
    for r in (6,8,10):
        finite_dominating_lift(n, part, transits, want, r)


def finite_dominating_lift(n, part, transits, edge_set, r, free=0):
    def is_transit(p):
        return p[0] >= n and p[-1] >= n
    low, high = part, part
    while 2*transits > n-2*free:
        high = low
        i = next(i for i,p in enumerate(low) if is_transit(p))
        p = low[i]
        low = low[:i] + [p[:2],p[1:]] + low[i+1:]
        transits -= 1
    if 2*transits == n-2*free or low is part:
        high = low
    L = r//2
    buckets = {n: [], n+1: [], -1: [], -2: []}
    for i, local in enumerate((low,high)):
        for p in local:
            marks = [v for v in (p[0],p[-1]) if v >= n]
            t = -2 if not marks else -1 if len(marks) == 2 else marks[0]
            buckets[t].append((i,p))
    patterns = [[p] for p in buckets[-2]]
    while buckets[-1]:
        pat = []
        if buckets[n]:
            i,p = buckets[n].pop()
            pat.append((i,p if p[-1] == n else p[::-1]))
        i,p = buckets[-1].pop()
        pat.append((i,p if p[0] == n else p[::-1]))
        if buckets[n+1]:
            i,p = buckets[n+1].pop()
            pat.append((i,p if p[0] == n+1 else p[::-1]))
        patterns.append(pat)
    for m in (n,n+1):
        assert len(buckets[m]) % 2 == 0
        while buckets[m]:
            i,p = buckets[m].pop()
            j,q = buckets[m].pop()
            patterns.append([(i,p if p[-1] == m else p[::-1]),
                             (j,q if q[0] == m else q[::-1])])
    out = set()
    for pattern in patterns:
        for rep in range(L):
            seq = []
            for j,(which,piece) in enumerate(pattern):
                c = ((rep+j)%L)*2 + which
                lifted = [v+2+c*n if v < n else v-n for v in piece]
                if seq:
                    assert seq[-1] == lifted[0]
                seq.extend(lifted if not seq else lifted[1:])
            assert len(set(seq)) == len(seq)
            es = {tuple(sorted(e)) for e in zip(seq,seq[1:])}
            assert not out & es
            out |= es
    want = set()
    for i in range(r):
        def idx(v):
            return v+2+i*n if v < n else v-n
        want.update(tuple(sorted((idx(u),idx(v)))) for u,v in edge_set)
    assert want == out
    assert len(patterns)*L <= r*n//2


def many_undominated(n, edges, labels):
    from fractions import Fraction
    C = {v for v, neigh in enumerate(labels) if len(neigh) == 2}
    U = {v for v, neigh in enumerate(labels) if not neigh}
    even_U = [v for v in U if sum(v in e for e in edges) % 2 == 0]
    assert len(even_U) <= 1
    forced = even_U[0] if even_U else None
    base = bounded_paths(n, edges, forbidden=forced, force_zero=bool(even_U))
    adj = [[] for _ in range(n)]
    for i,p in enumerate(base):
        adj[p[0]].append(i)
        adj[p[-1]].append(i)
    unused = set(range(len(base)))
    orient, pivots, free = [], {}, []
    while unused:
        endpoints = [v for v in range(n) if len(adj[v]) == 1 and adj[v][0] in unused]
        cycle = not endpoints
        a = endpoints[0] if endpoints else base[min(unused)][0]
        seq = [a]
        chain = []
        while (j := next((j for j in adj[seq[-1]] if j in unused), None)) is not None:
            unused.remove(j)
            p = base[j] if base[j][0] == seq[-1] else base[j][::-1]
            chain.append(p)
            seq.append(p[-1])
        if cycle:
            orient.extend(chain)
            continue
        endU = sum(v in U for v in (seq[0],seq[-1]))
        if endU == 2:
            pivot = next((j for j,v in enumerate(seq) if v in C),None)
            if pivot is None:
                free.append(chain.pop(0))
                orient.extend(chain)
            else:
                left = [p[::-1] for p in chain[:pivot][::-1]]
                right = chain[pivot:]
                pivots[left[0]] = 0
                pivots[right[0]] = 1
                orient.extend(left + right)
        elif ((endU and seq[0] in U) or
              (not endU and seq[0] in C and seq[-1] not in C)):
            orient.extend(p[::-1] for p in chain[::-1])
        else:
            orient.extend(chain)
    start = {p: pivots.get(p, labels[p[0]][0])
             for p in orient if p in pivots or p[0] not in C}
    pred = {p[-1]:p for p in orient}
    waiting = set(orient)-set(start)
    while waiting:
        avail = {p for p in waiting if p[0] not in pred or pred[p[0]] in start}
        if not avail:
            avail = {min(waiting)}
        for p in avail:
            start[p] = start.get(pred.get(p[0]),0)
        waiting -= avail
    part, spoke = list(free), set()
    for p in orient:
        a = start[p]
        assert (p[0],a) not in spoke
        spoke.add((p[0],a))
        q = (n+a,)+p
        if p[-1] in C:
            assert (p[-1],1-a) not in spoke
            spoke.add((p[-1],1-a))
            q += (n+1-a,)
        part.append(q)
    for v in range(n):
        if v in C and not adj[v]:
            part.append((n,v,n+1))
            spoke.update(((v,0),(v,1)))
        for a in labels[v]:
            if (v,a) not in spoke:
                part.append((v,n+a))
    f = len(free)
    z = sum(p[0] >= n and p[-1] >= n for p in part)
    assert 2*f <= len(U)
    assert 2*z >= len(C)-len(U)+2*f
    target = min(z,Fraction(n,2)-f)
    du,dv = (sum(a in lab for lab in labels) for a in (0,1))
    assert f+max(target,Fraction(du,2),Fraction(dv,2),Fraction(du+dv,2)-target) <= Fraction(n,2)
    assert all(len(set(p)) == len(p) for p in part)
    flat = [tuple(sorted(x)) for p in part for x in zip(p,p[1:])]
    want = set(edges) | {(v,n+a) for v,l in enumerate(labels) for a in l}
    assert set(flat) == want and len(flat) == len(want)
    finite_dominating_lift(n,part,z,want,6,free=f)


def main():
    obstruction = ((0,1),(1,2),(2,3),(3,4),(0,2),(2,4),(1,4),(1,3))
    assert direct(obstruction + tuple((u,5) for u in range(5)))[0] == 3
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
    for _ in range(900):
        n = rng.randrange(1, 9)
        edges = tuple(e for e in combinations(range(n), 2)
                      if rng.random() < (0.5 if n < 7 else 0.3))
        labels = [rng.choice(((0,), (1,), (0,1))) for _ in range(n)]
        dominating_pair(n,edges,labels)
    print("900 dominating-pair local constructions and 2700 finite lifted covers")
    almost = 0
    while almost < 300:
        n = rng.randrange(2, 9)
        edges = tuple(e for e in combinations(range(n), 2)
                      if rng.random() < (0.5 if n < 7 else 0.3))
        x = rng.randrange(n)
        labels = [rng.choice(((0,), (1,), (0,1))) for _ in range(n)]
        labels[x] = ()
        dominating_pair(n,edges,labels)
        almost += 1
    print("300 one-exception local constructions and 900 finite lifted covers")
    for _ in range(600):
        n = rng.randrange(2, 9)
        edges = tuple(e for e in combinations(range(n),2)
                      if rng.random() < (0.5 if n < 7 else 0.3))
        labels = []
        for u in range(n):
            labels.append(rng.choice(((0,), (1,), (0,1), (), ())
                          if sum(u in e for e in edges) % 2 else ((0,), (1,), (0,1))))
        many_undominated(n, edges, labels)
    print("600 local and finite covers with arbitrary odd undominated vertices")
    for _ in range(300):
        n = rng.randrange(2, 9)
        edges = tuple(e for e in combinations(range(n),2)
                      if rng.random() < (0.5 if n < 7 else 0.3))
        even = [u for u in range(n) if sum(u in e for e in edges) % 2 == 0]
        force = rng.choice(even) if even else None
        labels = [() if u == force or u not in even and rng.randrange(2)
                  else rng.choice(((0,), (1,), (0,1))) for u in range(n)]
        many_undominated(n, edges, labels)
    print("300 mixed-parity local and finite covers with at most one even exception")
    print(f"{lifts} exact symmetric lifts for universal mark sets")
    print(f"{count} exact Hall-deficiency comparisons; {doubles} exact double cones")


if __name__ == "__main__":
    main()
