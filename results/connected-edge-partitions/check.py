#!/usr/bin/env python3
"""Checks for the counterexamples to the Juenger-Reinelt-Pulleyblank conjecture. Standard library only, under two minutes.

1. H: 54 vertices, simple, cubic, bipartite, 3-edge-connected, no Hamiltonian cycle (counted by a frontier program,
   with K4, K_{3,3}, the cube and the Petersen graph as controls).
2. B: the cube with five vertices replaced by H - w: simple, cubic, bipartite, 134 + 134 vertices, 3-edge-connected.
3. B with every vertex of C replaced by three ports and two hubs is simple, cubic and 3-edge-connected.
4. The deficits and hub sizes of Section 3 for a range of s.
5. The complete construction on small skeletons: number of edges, simple, cubic, 3-edge-connected.
The proof itself does not use the results of 2 to 5.
"""
import itertools

if not __debug__:
    raise SystemExit("Run without -O so that the assertions are checked.")

D = {0: [1, 11, 15], 1: [2, 47], 2: [3, 13], 3: [4, 8], 4: [5, 15], 5: [6, 10], 6: [7, 30], 7: [8, 12], 8: [9],
     9: [10, 29], 10: [11], 11: [12], 12: [13], 13: [14], 14: [48, 15], 16: [17, 21, 28], 17: [24, 29],
     18: [19, 23, 30], 19: [20, 31], 20: [32, 21], 21: [33], 22: [23, 27, 28], 23: [29], 24: [25, 30], 25: [26, 31],
     26: [32, 27], 27: [33], 28: [31], 32: [52], 33: [53], 34: [35, 39, 46], 35: [42, 47], 36: [48, 37, 41],
     37: [49, 38], 38: [50, 39], 39: [51], 40: [41, 45, 46], 41: [47], 42: [48, 43], 43: [49, 44], 44: [50, 45],
     45: [51], 46: [49], 50: [52], 51: [53], 52: [53]}
H = [(u, v) for u in D for v in D[u]]
K4 = list(itertools.combinations(range(4), 2))
K33 = [(a, b) for a in range(3) for b in range(3, 6)]
CUBE = [(a, a ^ 1 << b) for a in range(8) for b in range(3) if a < a ^ 1 << b]
PETERSEN = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]


def adjacency(E):
    adj = {}
    for u, v in E:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    return adj


def simple_cubic(E):
    return len({frozenset(e) for e in E}) == len(E) and all(u != v for u, v in E) and {len(x) for x in adjacency(E).values()} == {3}


def colouring(E):
    adj = adjacency(E)
    s = next(iter(adj))
    col, todo = {s: 0}, [s]
    while todo:
        x = todo.pop()
        for y in adj[x]:
            if y not in col:
                col[y] = 1 - col[x]
                todo.append(y)
            elif col[y] == col[x]:
                return None
    return col if len(col) == len(adj) else None


def bridgeless(n, inc, ends, skip):
    """connected and without a bridge after removing edge number skip (iterative lowpoint search)"""
    num, low, count = [-1] * n, [0] * n, 1
    num[0] = 0
    stack = [(0, -1, iter(inc[0]))]
    while stack:
        v, pe, it = stack[-1]
        for e in it:
            if e == skip or e == pe:
                continue
            w = ends[e][0] ^ ends[e][1] ^ v
            if num[w] < 0:
                num[w] = low[w] = count
                count += 1
                stack.append((w, e, iter(inc[w])))
                break
            low[v] = min(low[v], num[w])
        else:
            stack.pop()
            if stack:
                u = stack[-1][0]
                low[u] = min(low[u], low[v])
                if low[v] > num[u]:
                    return False
    return count == n


def three_edge_connected(E):
    name = {v: i for i, v in enumerate(adjacency(E))}
    ends = [(name[u], name[v]) for u, v in E]
    inc = [[] for _ in name]
    for e, (u, v) in enumerate(ends):
        inc[u].append(e)
        inc[v].append(e)
    return all(bridgeless(len(name), inc, ends, e) for e in range(len(E)))


def hamiltonian_cycles(E):
    """number of Hamiltonian cycles, by a dynamic program over a vertex order"""
    adj = adjacency(E)
    n, inc, best = len(adj), {v: [i for i, e in enumerate(E) if v in e] for v in adj}, None
    for st in adj:
        done, order, width = {st}, [st], 0
        while len(order) < n:
            x = min(sorted({y for v in done for y in adj[v]} - done), key=lambda y: sum(-1 if z in done else 1 for z in adj[y]))
            done.add(x)
            order.append(x)
            width = max(width, sum((u in done) != (v in done) for u, v in E))
        if best is None or width < best[0]:
            best = (width, order)
    order = best[1]
    states, front, total = {(): 1}, [], 0
    for v in order:
        keep = [i for i in front if v not in E[i]]
        new = [i for i in inc[v] if i not in front]
        nxt = {}
        for s, c in states.items():
            lab = dict(zip(front, s))
            used = [i for i in front if v in E[i] and lab[i]]
            if len(used) > 2:
                continue
            for ch in itertools.combinations(new, 2 - len(used)):
                m = {i: lab[i] for i in keep}
                m.update({i: 0 for i in new})
                if len(used) == 2:
                    a, b = lab[used[0]], lab[used[1]]
                    if a == b:
                        total += c if v == order[-1] else 0
                        continue
                    m = {i: a if x == b else x for i, x in m.items()}
                elif len(used) == 1:
                    m[ch[0]] = lab[used[0]]
                else:
                    m[ch[0]] = m[ch[1]] = -1
                ren = {0: 0}
                key = tuple(ren.setdefault(m[i], len(ren)) for i in keep + new)
                nxt[key] = nxt.get(key, 0) + c
        states, front = nxt, keep + new
    return total


def substitute(K, v, R, r, tag):
    """replace the vertex v of K by R - r; new vertices are (tag, x)"""
    kn = [a if b == v else b for a, b in K if v in (a, b)]
    rn = [a if b == r else b for a, b in R if r in (a, b)]
    assert len(kn) == len(rn) == 3
    return ([e for e in K if v not in e] + [((tag, a), (tag, b)) for a, b in R if r not in (a, b)]
            + [(x, (tag, y)) for x, y in zip(kn, rn)])


def moebius(m):
    """Moebius ladder on m vertices, m even, m >= 4"""
    return [(i, (i + 1) % m) for i in range(m)] + [(i, i + m // 2) for i in range(m // 2)] if m > 4 else K4


def deficits(n, s):
    d = next(x for x in range(3 * n + 1, 3 * n + 4) if (x - 2 * s) % 3 == 0)
    return [d] * (n - 1) + [s + 3 * n - (n - 1) * d]


def hubs(s, d):
    t = 2 * s - d - 6
    assert t % 3 == 0
    a = t // 3 // 2 * 3
    return a, t - a


print("Hamiltonian cycles, controls K4, K33, cube, Petersen:", [hamiltonian_cycles(E) for E in (K4, K33, CUBE, PETERSEN)])
assert [hamiltonian_cycles(E) for E in (K4, K33, CUBE, PETERSEN)] == [3, 6, 6, 0]
assert not three_edge_connected([(0, 1), (1, 2), (2, 0)]) and three_edge_connected(K33)
col = colouring(H)
assert len(col) == 54 and simple_cubic(H) and sum(col.values()) == 27 and three_edge_connected(H) and hamiltonian_cycles(H) == 0
print("1. H: 54 vertices, simple, cubic, bipartite, 3-edge-connected, no Hamiltonian cycle")

B = CUBE
for v in range(5):
    B = substitute(B, v, H, 0, f"W{v + 1}")
col = colouring(B)
C = [v for v in col if col[v]]
n = len(C)
assert len(col) == 268 and n == 134 and simple_cubic(B) and three_edge_connected(B)
print("2. B: 268 vertices, simple, cubic, bipartite with classes of size", n, "and 3-edge-connected")

K = B
for c in C:
    K = substitute(K, c, K33, 0, ("G", c))
assert simple_cubic(K) and three_edge_connected(K)
print("3. skeleton with ports and hubs:", len(adjacency(K)), "vertices,", len(K), "edges, simple, cubic, 3-edge-connected")

s0 = 3 * n * n
for s in list(range(s0, s0 + 3000)) + [10 ** 6, 10 ** 9 + 7]:
    ds = deficits(n, s)
    assert sum(ds) == s + 3 * n and min(ds) >= 3 * n + 1 and max(ds) < s
    hs = [hubs(s, d) for d in ds]
    assert all(h % 3 == 0 and 3 <= h <= s - 10 for p in hs for h in p)
    assert sum(a + b + 6 for a, b in hs) + 3 * n == (2 * n - 1) * s == 267 * s
print("4. deficits and hub sizes are correct for s =", s0, "to", s0 + 2999, "and two larger values")


def construct(B, s):
    col = colouring(B)
    C = [v for v in col if col[v]]
    G = B
    for c, d in zip(C, deficits(len(C), s)):
        G = substitute(G, c, K33, 0, ("G", c))
        for i, h in enumerate(hubs(s, d)):
            G = substitute(G, (("G", c), 1 + i), moebius(2 * h // 3 + 2), 0, ("D", c, i))
    return G


for name, E, m, s in (("K33 with one vertex replaced by K33 minus a vertex", substitute(K33, 0, K33, 0, "x"), 5, 75),):
    G = construct(E, s)
    assert len(G) == (2 * m - 1) * s and simple_cubic(G) and three_edge_connected(G)
    print("5. full construction for", name + ", s =", s, ":", len(G), "edges, simple, cubic, 3-edge-connected")
print("all checks passed")
