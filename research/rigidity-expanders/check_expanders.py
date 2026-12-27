#!/usr/bin/env python3
"""Exact checks for PROOF.md (rigidity expanders of degree 2d). Standard library only.

1. The two base configurations of Section 6 (d = 2 and d = 3) satisfy conditions (C1)-(C3).
2. The product of the planar example with itself satisfies (C1)-(C3) in dimension 4 (Lemma 2).
3. The construction in Lemma 5 gives covers in which every G_ij is one cycle, for both examples;
   the cover of the planar example has generic rank 2n - 3 (rank modulo a prime).
4. The numbers of Section 8 prove the constant 1/2400 for the planar example with moved points.
Every check raises an exception when it fails.
"""
import itertools
import random
from fractions import Fraction as F

ARCS2 = [(5, 0), (0, 7), (0, 6), (2, 7), (6, 2), (3, 0), (5, 1), (1, 4), (1, 3), (4, 2), (6, 4), (4, 3),
         (7, 5), (7, 6), (2, 1), (3, 5)]
POS2 = [(2, -1), (-3, -1), (-1, -4), (-2, 0), (-4, 1), (3, 4), (4, -2), (2, -3)]
U2 = [1] * 16

ARCS3 = [(6, 0), (7, 5), (2, 4), (1, 6), (1, 4), (1, 8), (3, 7), (0, 3), (3, 5), (8, 3), (5, 1), (0, 1),
         (5, 2), (6, 5), (4, 6), (4, 8), (5, 8), (3, 6), (7, 2), (8, 0), (8, 7), (4, 0), (6, 7), (2, 3),
         (7, 4), (2, 1), (0, 2)]
POS3 = [(2, -1, -2), (1, 0, -1), (2, -1, 1), (-2, 0, 1), (2, -2, 0), (-1, -2, 0), (0, -1, -2), (0, 0, 1),
        (-1, 2, 2)]
U3 = [131, 22, 122, 157, 84, 50, 20, 54, 46, 57, 120, 46, 94, 236, 131, 11, 21, 94, 18, 41, 8, 157, 80, 22,
      8, 101, 100]

# Section 8: moved points and the numbers q(parent, child), in units of 10^-6.
POS8 = [(14, -6), (-19, -3), (-9, -27), (-13, 1), (-20, 4), (12, 23), (22, -10), (12, -17)]
Q8 = {(0, 5): -6887, (0, 7): 72841, (0, 6): -7959, (0, 3): 69341, (1, 5): -13592, (1, 4): -5332, (1, 3): 50118,
      (1, 2): 57572, (2, 7): -8052, (2, 6): 68765, (2, 4): 62716, (2, 1): -5356, (3, 0): -8466, (3, 1): -13988,
      (3, 4): 68720, (3, 5): 47331, (4, 1): 55765, (4, 2): -5964, (4, 6): 69263, (4, 3): -8291, (5, 0): 67945,
      (5, 1): 48722, (5, 7): -6840, (5, 3): -13133, (6, 0): 65183, (6, 2): -8735, (6, 4): -8535, (6, 7): 66971,
      (7, 0): -7241, (7, 2): 62745, (7, 5): 68711, (7, 6): -8575}


def need(ok, text):
    if not ok:
        raise RuntimeError("check failed: " + text)


def solve(columns, rhs):
    """Coefficients of rhs in the basis given by columns, or None when the columns are dependent."""
    d = len(columns)
    m = [[F(columns[j][k]) for j in range(d)] + [F(rhs[k])] for k in range(d)]
    for c in range(d):
        r = next((r for r in range(c, d) if m[r][c] != 0), None)
        if r is None:
            return None
        m[c], m[r] = m[r], m[c]
        m[c] = [z / m[c][c] for z in m[c]]
        for r in range(d):
            if r != c and m[r][c] != 0:
                w = m[r][c]
                m[r] = [a - w * b for a, b in zip(m[r], m[c])]
    return [m[k][d] for k in range(d)]


def diff(p, a, b):
    return tuple(x - y for x, y in zip(p[b], p[a]))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_contracting(arcs, p, u, d, name):
    """(C1) simple 2d-regular graph, in- and outdegree d, adjacent points distinct; (C2) bases; (C3) weights."""
    n = len(p)
    need(len({frozenset(e) for e in arcs}) == len(arcs) == d * n, name + ": simple graph with dn edges")
    into = [[e for e, (a, b) in enumerate(arcs) if b == v] for v in range(n)]
    out = [[e for e, (a, b) in enumerate(arcs) if a == v] for v in range(n)]
    need(all(len(into[v]) == len(out[v]) == d for v in range(n)), name + ": degrees")
    x = [diff(p, a, b) for a, b in arcs]
    need(all(dot(z, z) > 0 for z in x), name + ": distinct endpoints")
    need(all(z > 0 for z in u), name + ": positive weights")
    worst = F(0)
    for v in range(n):
        for o in out[v]:
            mu = solve([x[i] for i in into[v]], x[o])
            need(mu is not None, name + ": basis at a vertex")
            # unit vectors: lambda = mu * |x_i| / |x_o|
            total = sum(mu[k] ** 2 * F(dot(x[i], x[i]), dot(x[o], x[o])) * u[i] for k, i in enumerate(into[v]))
            need(total < u[o], name + ": contraction inequality")
            worst = max(worst, total / u[o])
    return worst


def connected_with_triangle(arcs, n):
    nb = [set() for _ in range(n)]
    for a, b in arcs:
        nb[a].add(b)
        nb[b].add(a)
    seen, todo = {0}, [0]
    while todo:
        for w in nb[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == n and any(nb[a] & nb[b] for a, b in arcs)


def product(arcs1, p1, u1, arcs2, p2, u2):
    n2 = len(p2)
    arcs, u = [], []
    for (a, b), w in zip(arcs1, u1):
        for y in range(n2):
            arcs.append((a * n2 + y, b * n2 + y))
            u.append(w)
    for (a, b), w in zip(arcs2, u2):
        for z in range(len(p1)):
            arcs.append((z * n2 + a, z * n2 + b))
            u.append(w)
    return arcs, [tuple(s) + tuple(t) for s in p1 for t in p2], u


def cycle_ids(verts, nbrs):
    """Label the vertices of a 2-regular graph by their cycle."""
    ident, count = {}, 0
    for s in verts:
        if s in ident:
            continue
        todo = [s]
        ident[s] = count
        while todo:
            v = todo.pop()
            for w in nbrs(v):
                if w not in ident:
                    ident[w] = count
                    todo.append(w)
        count += 1
    return ident, count


def rigid_cover(arcs, n, d, seed):
    """The construction in the proof of Lemma 5. Returns vertices, classes and the neighbour maps."""
    rng = random.Random(seed)
    at = [[e for e, z in enumerate(arcs) if v in z] for v in range(n)]
    words = sorted(set(itertools.permutations([c for c in range(d) for _ in range(2)])))
    verts = [(b, i, w) for b in range(n) for i in range(d) for w in words]
    colour = [dict(zip(at[b], w)) for b, i, w in verts]
    half = {}
    for k, (b, i, w) in enumerate(verts):
        for e in at[b]:
            half.setdefault((e, b, i, colour[k][e]), []).append(k)
    nb = [dict() for _ in verts]
    for e, (a, b) in enumerate(arcs):
        for i in range(d):
            for j in range(d):
                left, right = half[e, a, i, j], half[e, b, j, i][:]
                need(len(left) == len(right), "equal numbers of half-edges")
                rng.shuffle(right)
                for s, t in zip(left, right):
                    nb[s][e] = t
                    nb[t][e] = s
    switches = 0
    for i in range(d):
        for j in range(i, d):
            members = [k for k, z in enumerate(verts) if z[1] in (i, j)]

            def near(v, i=i, j=j):
                other = j if verts[v][1] == i else i
                return [nb[v][e] for e in nb[v] if colour[v][e] == other]
            ident, count = cycle_ids(members, near)
            parent = list(range(count))

            def root(z):
                while parent[z] != z:
                    z = parent[z]
                return z
            for e, (a, b) in enumerate(arcs):
                for s, t in {(i, j), (j, i)}:
                    group = half[e, a, s, t]
                    first = group[0]
                    for k in group[1:]:
                        if root(ident[k]) != root(ident[first]):
                            y, z = nb[first][e], nb[k][e]
                            nb[first][e], nb[z][e] = z, first
                            nb[k][e], nb[y][e] = y, k
                            parent[root(ident[k])] = root(ident[first])
                            switches += 1
    return verts, colour, nb, switches


def check_cover(arcs, n, d, seed, name):
    verts, colour, nb, switches = rigid_cover(arcs, n, d, seed)
    for k, (b, i, w) in enumerate(verts):
        need(len(set(nb[k].values())) == 2 * d, name + ": simple and 2d-regular")
        for e, t in nb[k].items():
            need({b, verts[t][0]} == set(arcs[e]) and nb[t][e] == k, name + ": covering map")
            need(verts[t][1] == colour[k][e], name + ": class of the neighbour")
    for i in range(d):
        for j in range(i, d):
            members = [k for k, z in enumerate(verts) if z[1] in (i, j)]

            def near(v, i=i, j=j):
                other = j if verts[v][1] == i else i
                return [t for t in nb[v].values() if verts[t][1] == other]
            need(all(len(near(v)) == 2 for v in members), name + ": two neighbours in each class")
            need(cycle_ids(members, near)[1] == 1, name + ": one cycle")
    return verts, nb, switches


def rank_mod(rows, q):
    rank, pivots = 0, {}
    for row in rows:
        row = {k: z % q for k, z in row.items() if z % q}
        while row:
            c = min(row)
            if c not in pivots:
                inv = pow(row[c], q - 2, q)
                pivots[c] = {k: z * inv % q for k, z in row.items()}
                rank += 1
                break
            w = row[c]
            for k, z in pivots[c].items():
                y = (row.get(k, 0) - w * z) % q
                if y:
                    row[k] = y
                else:
                    row.pop(k, None)
    return rank


def positive_definite(m):
    m = [row[:] for row in m]
    for c in range(len(m)):
        if m[c][c] <= 0:
            return False
        for r in range(c + 1, len(m)):
            w = m[r][c] / m[c][c]
            if w:
                m[r] = [a - w * b for a, b in zip(m[r], m[c])]
    return True


def check_constant(c):
    p, n = POS8, 8
    nb = [[] for _ in range(n)]
    for a, b in ARCS2:
        nb[a].append(b)
        nb[b].append(a)

    def square(a, b):
        x = diff(p, a, b)
        r = dot(x, x)
        return [[F(x[s] * x[t], r) for t in range(2)] for s in range(2)]
    q = {e: F(z, 10 ** 6) for e, z in Q8.items()}
    need(set(q) == {(a, b) for a in range(n) for b in nb[a]}, "a number for each directed edge")
    need(all(z < 1 for z in q.values()), "q < 1")
    for v in range(n):
        for parent in nb[v]:
            m = [[-c, F(0)], [F(0), -c]]
            for w in nb[v]:
                g = q[v, w] if w != parent else -q[parent, v] / (1 - q[parent, v])
                y = square(v, w)
                for s in range(2):
                    for t in range(2):
                        m[s][t] += g * y[s][t]
            need(positive_definite(m), "form at a vertex of the tree")
    # the base graph: L + K K^T - c is positive definite, where K spans the trivial motions
    big = [[F(0)] * 16 for _ in range(16)]
    for a, b in ARCS2:
        y = square(a, b)
        for s in range(2):
            for t in range(2):
                for g, h, sign in ((a, a, 1), (b, b, 1), (a, b, -1), (b, a, -1)):
                    big[2 * g + s][2 * h + t] += sign * y[s][t]
    motions = [[1, 0] * 8, [0, 1] * 8, [z for x, y in p for z in (-y, x)]]
    for k in motions:
        need(all(sum(big[r][s] * k[s] for s in range(16)) == 0 for r in range(16)), "trivial motions")
    for k in motions:
        for r in range(16):
            for s in range(16):
                big[r][s] += k[r] * k[s]
    for r in range(16):
        big[r][r] -= c
    need(positive_definite(big), "spectrum of the base graph")


def main():
    w2 = check_contracting(ARCS2, POS2, U2, 2, "planar example")
    need(connected_with_triangle(ARCS2, 8), "planar example: connected with a triangle")
    print("planar example: 8 vertices, largest ratio", w2, "=", round(float(w2), 5))
    w3 = check_contracting(ARCS3, POS3, U3, 3, "spatial example")
    need(connected_with_triangle(ARCS3, 9), "spatial example: connected with a triangle")
    print("spatial example: 9 vertices, largest ratio", round(float(w3), 5))
    arcs, pos, u = product(ARCS2, POS2, U2, ARCS2, POS2, U2)
    need(check_contracting(arcs, pos, u, 4, "product") == w2, "product: same ratio")
    print("product of two planar examples: dimension 4,", len(pos), "vertices")

    verts, nb, sw = check_cover(ARCS2, 8, 2, 1, "cover of the planar example")
    q = 2 ** 31 - 1
    rng = random.Random(2)
    pt = [(rng.randrange(q), rng.randrange(q)) for _ in verts]
    rows = []
    for k in range(len(verts)):
        for t in nb[k].values():
            if k < t:
                x, y = pt[k][0] - pt[t][0], pt[k][1] - pt[t][1]
                rows.append({2 * k: x, 2 * k + 1: y, 2 * t: -x, 2 * t + 1: -y})
    need(rank_mod(rows, q) == 2 * len(verts) - 3, "generic rank of the planar cover")
    print("cover of the planar example:", len(verts), "vertices,", sw, "switches, rank", 2 * len(verts) - 3)
    verts, nb, sw = check_cover(ARCS3, 9, 3, 1, "cover of the spatial example")
    print("cover of the spatial example:", len(verts), "vertices,", sw, "switches")

    check_constant(F(1, 2400))
    print("constant 1/2400 for the planar example with moved points")
    print("all checks passed")


if __name__ == "__main__":
    main()
