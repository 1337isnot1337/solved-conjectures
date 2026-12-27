"""Checks for RANKING.md. Usage: python3 check_ranking.py
Part 1 (exact rational arithmetic, random single edges, all three problems). In the coordinates of the planes of an
edge the inverse Gram matrix is N = diag(b_i I_2) - sum_j b_j g_j g_j^T - a m m^T with g_j = c_j - m.
  Lemma 4: on a counted label 1/b_i is the least eigenvalue of A_i^T A_i and A_i v_i is perpendicular to the other planes.
  Lemma 5: deleting any label with the stated B_1, q, beta gives the same formula for the remaining labels.
  Theorems 1, 2: a farthest center, and a label of least d, belong to counted labels as claimed, at every stage.
Part 2 (floating point): the two edges of order twelve in ranking.json."""
from fractions import Fraction as F
import json, os, random


def inverse(M):
    n = len(M)
    M = [r[:] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for k in range(n):
        p = next(i for i in range(k, n) if M[i][k])
        M[k], M[p] = M[p], M[k]
        q = M[k][k]
        M[k] = [x / q for x in M[k]]
        for i in range(n):
            if i != k and M[i][k]:
                f = M[i][k]
                M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    return [r[n:] for r in M]


def positive(M):
    M = [r[:] for r in M]
    for k in range(len(M)):
        if M[k][k] <= 0:
            return False
        for i in range(k + 1, len(M)):
            f = M[i][k] / M[k][k]
            M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    return True


def span(vs):
    vs = [v for v in vs if any(v)]
    if not vs:
        return 0
    return 2 if any(vs[0][0] * v[1] != vs[0][1] * v[0] for v in vs) else 1


def outer(M, s, v):
    for x, p in enumerate(v):
        if p:
            for y, q in enumerate(v):
                M[x][y] += s * p * q


def form(b, g, a, m):
    """N for lists b (coefficients), g (vectors c_j - m), the number a and the vector m."""
    n = len(m)
    M = [[F(0)] * n for _ in range(n)]
    for j, bj in enumerate(b):
        M[2 * j][2 * j] += bj
        M[2 * j + 1][2 * j + 1] += bj
        outer(M, -bj, g[j])
    outer(M, -a, m)
    return M


def drop(v, i):
    return v[:2 * i] + v[2 * i + 2:]


def sample(kind):
    r = random.randint(2, 5)
    b = [F(random.randint(1, 6), random.randint(1, 3)) for _ in range(r)]
    g = [[F(0)] * (2 * r) for _ in range(r)]
    p = random.choice((.3, .6, .9))
    for j in range(r):
        for i in range(j):
            if random.random() < p:
                g[j][2 * i:2 * i + 2] = [F(random.randint(-3, 3), 6), F(random.randint(-3, 3), 6)]
    a, m = F(0), [F(0)] * (2 * r)
    if kind == "free":        # the weighted sum of the g_j must vanish
        for x in range(2 * r):
            js = [j for j in range(r) if j > x // 2]
            if js:
                g[js[-1]][x] = -sum((b[j] * g[j][x] for j in js[:-1]), F(0)) / b[js[-1]]
    if kind == "height":
        a = F(random.randint(1, 9), random.randint(1, 3))
        m = [sum(b[j] * g[j][x] for j in range(r)) / a for x in range(2 * r)]
    N = form(b, g, a, m)
    return (b, g, a, m, N) if positive(N) else None


def depths(g):
    r = len(g)
    d = [0] * r
    for i in range(r - 1, -1, -1):
        v = [g[j][2 * i:2 * i + 2] for j in range(r)]
        if span(v) == 2:
            d[i] = 1 + max(d[j] for j in range(r) if any(v[j]))
    return d


def exact():
    random.seed(11)
    done = {"free": 0, "height": 0, "pinned": 0}
    counted = full = deletions = theorem1 = stages = 0
    while min(done.values()) < 150:
        kind = min(done, key=done.get)
        s = sample(kind)
        if s is None:
            continue
        done[kind] += 1
        b, g, a, m, N = s
        r = len(b)
        G = inverse(N)
        rows = [[g[j][2 * i:2 * i + 2] for j in range(r)] for i in range(r)]
        isfull = [span(v) == 2 for v in rows]
        for i in range(r):
            R = [[G[2 * i + x][2 * i + y] - (1 / b[i] if x == y else 0) for y in (0, 1)] for x in (0, 1)]
            det = R[0][0] * R[1][1] - R[0][1] ** 2
            assert R[0][0] >= 0 and R[1][1] >= 0 and det >= 0 and (det > 0) == isfull[i]
            if isfull[i]:
                full += 1
            else:                                         # Lemma 4
                counted += 1
                u = next((v for v in rows[i] if any(v)), [F(0), F(1)])
                v = (-u[1], u[0])
                assert all(R[x][0] * v[0] + R[x][1] * v[1] == 0 for x in (0, 1))
                assert all(G[y][2 * i] * v[0] + G[y][2 * i + 1] * v[1] == 0 for y in range(2 * r) if y // 2 != i)
            deletions += 1                                # Lemma 5, valid for every label
            c = [x + y for x, y in zip(m, g[i])]
            beta = a + b[i]
            q = [F(0)] * (2 * r) if kind == "pinned" else [b[i] * x / beta for x in c]
            B1 = [row[:] for row in N]
            outer(B1, b[i], [x - y for x, y in zip(c, q)])
            outer(B1, a, q)
            B = [drop(row, i) for row in drop(B1, i)]
            keep = [j for j in range(r) if j != i]
            g2 = [drop(g[j], i) for j in keep]
            m2 = drop([x - y for x, y in zip(m, q)], i)
            a2 = F(0) if kind == "pinned" else beta
            assert positive(B) and B == form([b[j] for j in keep], g2, a2, m2)
            assert all(sum(b[j] * h[x] for j, h in zip(keep, g2)) == a2 * m2[x] for x in range(len(m2))) or kind == "pinned"
        # last label in the proof of Theorem 1: farthest center from the origin
        if kind == "free":                                # any origin may be used, take a random one
            o = [F(random.randint(-4, 4), 3) for _ in range(2 * r)]
        else:
            o = m
        def norm(v):
            return sum(v[x] * G[x][y] * v[y] for x in range(2 * r) for y in range(2 * r))
        size = [norm([x + y for x, y in zip(o, g[i])]) for i in range(r)]
        for i in range(r):
            if size[i] == max(size) and not any(g[i]):
                assert not any(map(any, g))
                theorem1 += 1
        # last label in the proof of Theorem 2: least d, kept through all deletions
        d, rest = depths(g), list(range(r))
        while rest:
            i = min(rest, key=lambda k: (d[k], random.random()))
            assert span([g[j][2 * i:2 * i + 2] for j in rest]) < 2
            rest.remove(i)
            stages += 1
    print(f"exact part: {done}, {counted} counted and {full} full labels, {deletions} deletions, "
          f"{theorem1} farthest centers at the mean point, {stages} stages: all checks pass")


def example():
    import numpy as np
    s = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "ranking.json")))
    r, roots, extra = s["order"], s["roots"], s["private"]
    X = np.zeros((2 * r, r))
    for i, j, v in s["gamma"]:
        assert i < 2 * j
        X[i, j] = v
    y, x = [roots, roots + 1], [r - 2, r - 1]
    b = np.ones(r)
    b[y] = s["b_y"]
    # Coordinates: sqrt(b_i) A_i are the columns of S = (I - X X^T)^(-1/2), and sqrt(b_j) c_j = S X_j.
    w, V = np.linalg.eigh(np.eye(2 * r) - X @ X.T)
    assert w.min() > 0
    S = V @ np.diag(w ** -.5) @ V.T
    A = [S[:, 2 * i:2 * i + 2] / b[i] ** .5 for i in range(r)]
    c = [S @ X[:, i] / b[i] ** .5 for i in range(r)]
    # An orthogonal map O that exchanges the data of x_1, x_2 with those of y_1, y_2.
    old = np.column_stack([A[i] for i in x + y] + [c[i] for i in x + y])
    new = np.column_stack([A[i] for i in y + x] + [c[i] for i in y + x])
    print(f"order {r}: Gram matrices of the common labels agree to {np.abs(old.T @ old - new.T @ new).max():.1e}")
    P, _, Q = np.linalg.svd(new @ old.T)
    O = P @ Q
    assert np.abs(O @ old - new).max() < 1e-12 and np.abs(O @ O.T - np.eye(2 * r)).max() < 1e-12
    swap = {x[0]: y[0], x[1]: y[1], y[0]: x[0], y[1]: x[1]}
    label = [swap.get(i, i + r) for i in range(r)]        # position i of F carries this label
    data = {i: (A[i], c[i]) for i in range(r)}
    data.update({label[i]: (O @ A[i], O @ c[i]) for i in range(r) if i not in swap})
    status = []
    for name, E in (("E", list(range(r))), ("F", label)):
        M = np.column_stack([data[i][0] for i in E])
        C = np.column_stack([data[i][1] for i in E])
        eq = sum(bi * (data[i][0] @ data[i][0].T - np.outer(data[i][1], data[i][1])) for bi, i in zip(b, E))
        g = np.linalg.solve(M, C)                         # g[2i:2i+2, j] = gamma_ij in positions
        early = max(np.abs(g[2 * i:2 * i + 2, j]).max() for i in range(r) for j in range(i + 1))
        gn = X if name == "E" else np.sqrt(b)[None] * g / np.repeat(np.sqrt(b), 2)[:, None]
        low = [np.linalg.svd(gn[2 * i:2 * i + 2], compute_uv=False)[1] ** 2 for i in range(r)]
        yes = {E[i] for i in range(r) if low[i] < 1e-20}
        status.append((set(E), yes))
        rest = min(v for i, v in enumerate(low) if E[i] not in yes)
        print(f"edge {name}: equation error {np.abs(eq - np.eye(2 * r)).max():.1e}, forbidden terms {early:.1e}, "
              f"condition {np.linalg.cond(M):.1f}, counted labels {sorted(yes)}, least eigenvalue on full labels {rest:.4f}")
        assert np.abs(eq - np.eye(2 * r)).max() < 1e-12 and early < 1e-12 and rest > .019
    (E, a), (G, d) = status
    assert a == set(x) and d == set(y) and E & G == set(x + y)
    assert all(any(i in S and i not in k for S, k in status) for i in E | G)
    print("every label is full on an edge, so this system is not ranked")


if __name__ == "__main__":
    exact()
    example()
