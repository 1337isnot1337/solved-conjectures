"""Exact finite checks for proof.md, limit.md and global.md. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("inconsistent pair or coefficient")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(t, x):
    return tuple(t * v for v in x)


def check(n):
    r, s = n // 2, n - n // 2
    N = n + 1
    I = frozenset(range(N))
    vertices = [frozenset(A) for a in sorted({r, s})
                for A in combinations(range(N), a)]
    adjacent = {A: {i: I - A - {i} for i in I - A} for A in vertices}
    edges = [(A, B, i) for A in vertices for i, B in adjacent[A].items()
             if tuple(sorted(A)) < tuple(sorted(B))]
    h = {A: [0] * N for A in vertices}
    U = frozenset(range(3, 2 + r))
    V = I - U - {0, 1, 2}
    path = (U | {0}, V | {1}, U | {2}, V | {0}, U | {1}, V | {2})
    for A, B in zip(path, path[1:] + path[:1], strict=True):
        i, = I - A - B
        h[A][i], h[B][i] = 1, -1
    require(all(sum(h[A]) == 0 for A in vertices))

    v = {A: tuple(Q(j in A) - Q(len(A), N) for j in range(N)) for A in vertices}
    norm2 = {A: dot(v[A], v[A]) for A in vertices}
    p, d = {}, {}
    for A in vertices:
        b = n - len(A)
        # Tangent motion at the stationary pair, then the chart shear.
        p[A] = tuple(-Q(sum(h[B][j] for B in adjacent[A].values()), b)
                     if j in A else Q(0) for j in range(N))
        require(sum(p[A]) == 0)
        d[A] = add(h[A], p[A])

    def shear(A, x):
        z = {i: dot(x, h[B]) for i, B in adjacent[A].items()}
        mean = Q(sum(z.values()), len(z))
        return tuple(z[j] - mean if j in z else Q(0) for j in range(N))

    w = {A: shear(A, p[A]) for A in vertices}

    # Direct expansion of the normalized vectors through second order.
    # The scaling in the paper cancels the constant square roots.
    def coefficient(A, B, zA, zB):
        value = dot(v[A], v[B])
        require(value == -Q(r * s, N))
        require(dot(v[A], d[B]) + dot(v[B], d[A]) == 0)
        num = dot(d[A], d[B]) + dot(v[A], zB) + dot(v[B], zA)
        def denominator(X, z):
            require(dot(v[X], d[X]) == 0)
            return (dot(d[X], d[X]) + 2 * dot(v[X], z)) / (2 * norm2[X])
        return num - value * (denominator(A, zA) + denominator(B, zB))

    raw = []
    for A, B, i in edges:
        require(h[A][i] == -h[B][i] and adjacent[B][i] == A)
        raw.append(coefficient(A, B, w[A], w[B]))
        for X, Y in ((A, B), (B, A)):
            # Test the first variation in a basis of the actual face.
            j = min(X)
            for k in X - {j}:
                e = tuple(int(a == k) - int(a == j) for a in range(N))
                gradient = (dot(e, d[Y]) + dot(shear(X, e), v[Y])
                            - dot(v[X], v[Y]) * dot(e, d[X]) / norm2[X])
                require(gradient == 0)

    total = sum(raw)
    expected = 3 * (r - 1) * (s - 1) * (Q(1, r) + Q(1, s))
    if n == 4:
        require(total == 0)
    else:
        require(total == expected and total > 0)
    mean = total / len(edges)

    # A spanning tree of the line graph, using the first edge at each
    # vertex as a hub. Move each discrepancy to its parent.
    incident = {A: [] for A in vertices}
    for t, (A, B, _) in enumerate(edges):
        incident[A].append(t)
        incident[B].append(t)
    links = [[] for _ in edges]
    for A, ids in incident.items():
        for j in ids[1:]:
            links[ids[0]].append((j, A))
            links[j].append((ids[0], A))
    parent = {0: None}
    order = [0]
    for f in order:
        for g, X in links[f]:
            if g not in parent:
                parent[g] = (f, X)
                order.append(g)
    require(len(order) == len(edges))
    correction = {A: [Q(0)] * N for A in vertices}
    residual = [c - mean for c in raw]
    for f in reversed(order[1:]):
        g, X = parent[f]
        correction[X][edges[f][2]] += residual[f]
        correction[X][edges[g][2]] -= residual[f]
        residual[g] += residual[f]
    require(residual[0] == 0)
    z = {}
    for A in vertices:
        require(sum(correction[A]) == 0 and all(correction[A][i] == 0 for i in A))
        z[A] = add(w[A], correction[A])
    for A, B, i in edges:
        require(coefficient(A, B, z[A], z[B]) == mean)
    print(f"n={n}  pairs={len(edges)}  total={total}  corrected={mean}")


def check_cube():
    """All eight facets, all ordered pairs of orthants and of generators."""
    t = Q(1, 8)
    C = (1 - t*t) / (2 * (1 + t*t))
    require(C == Q(63, 130))
    eta = (1, 1, -1, -1)
    count = tight = 0
    slack = None
    for i, sign in product(range(4), (-1, 1)):
        cones = {}
        for s in product((-1, 1), repeat=4):
            if s[i] != sign:
                continue
            bias = t * s[0] * s[1] * s[2] * s[3]
            w = tuple(s[j] * (1 + eta[j] * bias) for j in range(4))
            require(dot(w, w) == 4 * (1 + t*t))
            rays = [tuple(s[j] if bit[j] else 0 for j in range(4))
                    for bit in product((0, 1), repeat=4)
                    if bit[i] and sum(bit) < 4]
            cones[s] = rays + [w]
        for s, r in product(cones, repeat=2):
            X, Y = cones[s], cones[r]
            matched = dot(s, r) == -2
            axis = add(X[-1], Y[-1]) if matched else X[0]
            require(axis[i] > 0 if sign > 0 else axis[i] < 0)
            for k, y in enumerate(Y):
                image = add(scale(2*dot(axis, y) / Q(dot(axis, axis)), axis),
                            scale(-1, y))
                require(dot(image, image) == dot(y, y))
                for j, x in enumerate(X):
                    q = dot(x, y) + C * dot(x, image)
                    if matched and j == k == 7:
                        require(q == 0 and image == x)
                        tight += 1
                    else:
                        require(q > 0)
                        slack = q if slack is None else min(slack, q)
                    count += 1
    require((count, tight) == (32768, 64))
    print(f"cube  ray pairs={count}  tight={tight}  least positive slack={slack}")


def check_constants():
    # Endpoint estimates and energy comparison in global.md.
    def upper(t):
        return (3*t/5 - Q(1, 18)) / (2*t/5 + Q(1, 18))

    def lower(t):
        return (3*t/5 + Q(15, 8)) / (2*t/5 + 2)

    split = Q(9, 20)
    require(upper(split) == Q(193, 212) < lower(Q(0)) == Q(15, 16))
    require(upper(Q(1, 2)) == Q(22, 23) < lower(split) == Q(429, 436))
    t = Q(12, 25)
    require(t*t < Q(5, 18)*Q(5, 6))
    p = 2*t/5
    require(p == Q(24, 125) and (p + Q(2, 3))/(p + Q(1, 9)) < 3)

    # The difference after clearing denominators is quadratic in c.
    def difference(c):
        d = (5-c)/4
        x, y = p + d/9, p + 2*d/3
        z = 2*p + d/9 + 2*c/3
        return x*(2*z + 3*p + Q(4, 9)) - y*z

    c0, plus, minus = map(difference, (Q(0), Q(1), Q(-1)))
    a, b = (plus + minus)/2 - c0, (plus - minus)/2
    require((a, b, c0) == (Q(23, 324), -Q(1367, 6750), Q(149399, 1012500)))
    disc = b*b - 4*a*c0
    require(disc == -Q(90671, 102515625))
    print(f"four  energy slack={Q(25, 108)-t*t}  discriminant={disc}")


def check_components():
    # Enumerate all subgraphs by choosing edges. Ignore isolated vertices.
    vertices = [frozenset(pair) for pair in combinations(range(5), 2)]
    edges = [(a, b) for a, b in combinations(vertices, 2) if not a & b]
    counts = {}
    for mask in range(1, 1 << len(edges)):
        graph = {}
        for j, (a, b) in enumerate(edges):
            if mask >> j & 1:
                graph.setdefault(a, set()).add(b)
                graph.setdefault(b, set()).add(a)
        if any(len(row) < 2 for row in graph.values()):
            continue
        seen = {next(iter(graph))}
        while True:
            reached = seen.union(*(graph[a] for a in seen))
            if reached == seen:
                break
            seen = reached
        if len(seen) != len(graph):
            continue
        m = len(graph)
        branches = {a for a in graph if len(graph[a]) == 3}
        b = len(branches)
        counts[m, b] = counts.get((m, b), 0) + 1
        if m == 5:
            require(b == 0 and all(sum(i in a for a in graph) == 2
                                   for i in range(5)))
        elif m in (6, 7):
            require(b <= 2)
        elif m == 8:
            x, y = set(vertices) - seen
            require(not x & y and b <= 4)
            e, = set(range(5)) - x - y
            require(all(len(graph[a]) == 2 for a in seen if e in a))
        elif m == 9:
            require(b <= 6)
            if b == 6:
                x, = set(vertices) - seen
                i, j = x
                for a in branches:
                    if i in a:
                        neighbours = set()
                        for v in graph[a]:
                            if v in branches:
                                neighbours.add(v)
                            else:
                                neighbours.update(graph[v] - {a})
                        require(neighbours == {v for v in branches if j in v})
        else:
            require(m == 10)
            if b in (6, 8):
                for a in seen - branches:
                    for c in graph[a]:
                        cycle = {v for v in vertices if len(v & c) == 1}
                        require(sum(len(graph[v] & cycle) for v in cycle) >= 10)
        if b == 4:
            paths = []
            for a in branches:
                for v in graph[a]:
                    prev = a
                    while v not in branches:
                        w, = graph[v] - {prev}
                        prev, v = v, w
                    require(v != a)
                    paths.append((a, v))
            require(any(paths.count(pair) == 1 for pair in paths))
    print("connected supports by (size, degree-three count)", sorted(counts.items()))


if __name__ == "__main__":
    for dimension in range(4, 10):
        check(dimension)

    check_cube()
    check_constants()
    check_components()
