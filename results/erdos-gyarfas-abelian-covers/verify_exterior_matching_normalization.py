#!/usr/bin/env python3
"""BFS and shortest-layer finite-state replay for exterior matching normalization."""

from collections import deque
from random import Random


def edge(a, b):
    return tuple(sorted((a, b)))


def path_edges(p):
    return {edge(a, b) for a, b in zip(p, p[1:])}


def oriented(n, edges, matching):
    out, back = [[] for _ in range(n)], [[] for _ in range(n)]
    for a, b in sorted(edges):
        assert a % 2 != b % 2
        if (a % 2 == 0) != ((a, b) in matching):
            a, b = b, a
        out[a].append(b)
        back[b].append(a)
    return out, back


def bfs(out, s):
    distance, parent = {s: 0}, {}
    q = deque([s])
    while q:
        v = q.popleft()
        for u in out[v]:
            if u not in distance:
                distance[u], parent[u] = distance[v] + 1, v
                q.append(u)
    return distance, parent


def shortest_cycle(n, edges, matching):
    out, back = oriented(n, edges, matching)
    best = None
    certificate = None
    for s in range(n):
        d, parent = bfs(out, s)
        for v in back[s]:
            if v in d and (best is None or d[v] + 1 < best):
                best, certificate = d[v] + 1, (s, v, parent)
    if certificate is None:
        return None
    s, v, parent = certificate
    walk = [v]
    while v != s:
        v = parent[v]
        walk.append(v)
    return list(reversed(walk)) + [s]


def shortest_dag_hit(n, edges, matching, ports, s, t, cycle):
    out, back = oriented(n, edges | ports, matching)
    d, _ = bfs(out, s)
    if t not in d:
        return None, None
    dt, _ = bfs(back, t)
    span = d[t]
    seed = (s, False, 0)
    parent = {seed: None}
    q = deque([seed])
    while q:
        state = q.popleft()
        u, last, count = state
        if u == t and count == 2:
            walk = []
            while state is not None:
                walk.append(state[0])
                state = parent[state]
            return span, list(reversed(walk))
        for v in out[u]:
            if v not in dt or d[u] + 1 + dt[v] != span:
                continue
            hit = edge(u, v) in cycle
            new = (v, hit, min(2, count + int(hit and not last)))
            if new not in parent:
                parent[new] = state
                q.append(new)
    return span, None


def greatest_overlap(out, back, s, t, c):
    d, _ = bfs(out, s)
    if t not in d:
        return None
    dt, _ = bfs(back, t)
    length = d[t]
    val = {s: 0}
    for u in d:  # BFS discovery order is layer order.
        if u not in val:
            continue
        for v in out[u]:
            if v in dt and d[u] + 1 + dt[v] == length:
                val[v] = max(val.get(v, -1), val[u] + int(edge(u, v) in c))
    return val[t]


def bad_shortest_cycle(n, edges, matching, c):
    out, back = oriented(n, edges, matching)
    for u in range(n):
        for v in out[u]:
            if edge(u, v) in c:
                continue
            d, hit = shortest_dag_hit(n, edges, matching, set(), v, u, c)
            if d == len(c) - 1:
                if hit is not None or 2 * greatest_overlap(out, back, v, u, c) > len(c):
                    return True
    return False


def brute_bad_cycle(out, c):
    def dfs(root, path, prev):
        for v in out[path[-1]]:
            if v == root and len(path) == len(c):
                bits = [edge(a, b) in c for a, b in zip(path, path[1:] + path[:1])]
                g = sum(bits)
                if 0 < g < len(c):
                    runs = sum(b and not bits[i-1] for i, b in enumerate(bits))
                    if runs >= 2 or 2 * g > len(c):
                        return True
            if len(path) < len(c) and v not in prev and v > root:
                if dfs(root, path + [v], prev | {v}):
                    return True
        return False
    return any(dfs(s, [s], {s}) for s in range(len(out)))


def normalize(n, edges, matching, pairs):
    history = []
    while True:
        cw = shortest_cycle(n, edges, matching)
        if cw is None:
            return matching, None, history
        c = path_edges(cw)
        assert len(c) == len(cw) - 1
        if history:
            assert len(c) < history[-1]
        multi = False
        for ports, s, t, bound in pairs:
            d, witness = shortest_dag_hit(n + 3, edges, matching, ports, s, t, c)
            assert d is None or d >= bound
            multi |= (d == bound and witness is not None)
        if not multi and not bad_shortest_cycle(n, edges, matching, c):
            return matching, c, history
        history.append(len(c))
        matching = matching ^ c
        assert set(v for e in matching for v in e) == set(range(n))
        assert len(matching) * 2 == n


def brute(out, s, t, cycle, depth_limit):
    good = False
    shortest = None

    def dfs(v, seen, length, last, runs):
        nonlocal good, shortest
        if v == t:
            if shortest is None or length < shortest:
                shortest, good = length, runs >= 2
            elif length == shortest:
                good |= runs >= 2
            return
        if length >= min(shortest if shortest is not None else depth_limit, depth_limit):
            return
        for u in out[v]:
            if u in seen:
                continue
            hit = edge(u, v) in cycle
            dfs(u, seen | {u}, length + 1, hit, runs + int(hit and not last))

    dfs(s, {s}, 0, False, 0)
    return shortest, good


def finite_dag_test():
    n = 8
    m = {edge(i, i ^ 1) for i in range(0, n, 2)}
    optional = [edge(a, b) for a in range(0, n, 2) for b in range(1, n, 2) if a ^ 1 != b]
    s, t = n + 1, n + 2
    pairs = [({edge(s, 0), edge(7, t)}, s, t),
             ({edge(s, 2), edge(s, 4), edge(1, t), edge(5, t)}, s, t),
             ({edge(s, 6), edge(3, t)}, s, t)]
    count = positive = cycles = bad_cycles = 0
    for mask in range(1 << len(optional)):
        g = m | {e for i, e in enumerate(optional) if (mask >> i) & 1}
        cw = shortest_cycle(n, g, m)
        c = path_edges(cw) if cw else set()
        if c:
            out, _ = oriented(n, g, m)
            bad = bad_shortest_cycle(n, g, m, c)
            assert bad == brute_bad_cycle(out, c)
            if bad:
                shorter = shortest_cycle(n, g, m ^ c)
                assert shorter is not None and len(shorter) - 1 < len(c)
                bad_cycles += 1
            cycles += 1
        for ports, s, t in pairs:
            out, _ = oriented(n + 3, g | ports, m)
            d, found = shortest_dag_hit(n + 3, g, m, ports, s, t, c)
            assert brute(out, s, t, c, n + 1) == (d, found is not None)
            if found:
                assert len(found) == d + 1 and len(set(found)) == len(found)
                assert all(b in out[a] for a, b in zip(found, found[1:]))
                positive += 1
            count += 1
    return count, positive, cycles, bad_cycles


def necklace(sizes, gaps, wrap):
    k = len(sizes)
    nextblock = 0

    def blocks(z):
        nonlocal nextblock
        p = [x for i in range(nextblock, nextblock + z) for x in (2*i, 2*i+1)]
        nextblock += z
        return p

    r = [blocks(z) for z in sizes]
    pair_gaps = [(blocks(z), blocks(z)) for z in gaps]
    c = [v for i, run in enumerate(r[:-1]) for v in run + pair_gaps[i][0]]
    c += r[-1] + blocks(wrap)
    g = path_edges(c + c[:1])
    for i, (_, alt) in enumerate(pair_gaps):
        g |= path_edges([r[i][-1]] + alt + [r[i+1][0]])
    n = 2 * nextblock
    m = {edge(v, v ^ 1) for v in range(0, n, 2)}
    assert m <= g
    s, t = n+1, n+2
    bound = sum(2*z - 1 for z in sizes) + sum(2*z + 1 for z in gaps) + 2
    ports = {edge(s, r[0][0]), edge(r[-1][-1], t)}
    return n, g, m, [(ports, s, t, bound)]


def main():
    count, positives, cycles, bad_cycles = finite_dag_test()
    rng = Random(296)
    histories = []
    for k in range(2, 10):
        for j in range(30):
            sizes = [rng.randrange(1, 5) for _ in range(k)]
            gaps = [rng.randrange(1, 5) for _ in range(k-1)]
            wrap = sum(sizes) + sum(gaps) + rng.randrange(1, 6)
            n, g, m, pairs = necklace(sizes, gaps, wrap)
            end_m, c, h = normalize(n, g, m, pairs)
            assert h and c and len(c) < h[0]
            assert end_m != m
            histories.append(len(h))
    assert positives and histories and cycles
    # Two shortest 8-cycles share a 5-edge matched-bounded path;
    # their difference is an alternating 6-cycle after switching.
    common = list(range(6))
    c1 = path_edges(common + [6, 7, 0])
    c2 = path_edges(common + [8, 9, 0])
    g = c1 | c2
    m = {edge(i, i+1) for i in range(0, 10, 2)}
    c = path_edges(shortest_cycle(10, g, m))
    out, _ = oriented(10, g, m)
    assert len(c) == 8 and bad_shortest_cycle(10, g, m, c) and brute_bad_cycle(out, c)
    assert len(normalize(10, g, m, [])[1]) == 6
    bad_cycles += 1

    # A separate 10-cycle shields a fixed-matching 12-cycle from the
    # local normalization, even though rematching reveals a 6-cycle.
    n, g, m, _ = necklace([1, 1], [1], 3)
    release = path_edges(shortest_cycle(n, g, m))
    assert len(release) == 12
    c10 = path_edges(list(range(n, n+10)) + [n])
    ext = g | c10 | {edge(1, n)}
    initial = m | {edge(i, i+1) for i in range(n, n+10, 2)}
    _, c, h = normalize(n+10, ext, initial, [])
    assert len(c) == 10 and not h
    assert len(path_edges(shortest_cycle(n+10, ext, initial ^ release))) == 6
    empty = {edge(i, i+1) for i in range(0, 8, 2)}
    assert normalize(8, empty, empty, [])[1] is None
    print(f"{count} shortest-DAG versus enumeration cases ({positives} multi-run), "
          f"{len(histories)} strictly descending necklaces, "
          f"maximum {max(histories)} flips; "
          f"{cycles} shortest-cycle overlap checks ({bad_cycles} strict cycle-only drops)")


if __name__ == "__main__":
    main()
