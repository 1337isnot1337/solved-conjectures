#!/usr/bin/env python3
"""Numerical cross-checks for PROOF.md. Not part of the proof. Needs numpy.

1. Lemma 2: derivative of G along a great circle, for a random odd cubic plus quintic on S^3.
2. Lemma 7 and Step 1 for g = x1 x2 x3 on S^2 (the known example for j = 2):
   the first-order equation holds, and N(x)x + Cx is constant on the maximum points.
3. Section 5, equation (3): the linear system for the skew operators has no solution for sample
   groups with m >= 3, in both cases (A) and (B). It has a solution for m = 2.
"""
import itertools
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O: the checks are assertions.")

rng = np.random.default_rng(1)


def basis(u):
    """Orthonormal basis of the hyperplane orthogonal to u, as rows."""
    return np.linalg.svd(u[None])[2][1:]


def unit(x):
    return x / np.linalg.norm(x)


def cubature(m):
    """Nodes and weights on S^{m-1} (m = 2, 3), exact for degree <= 12, total mass 1."""
    if m == 2:
        t = np.arange(24) * 2 * np.pi / 24
        return np.c_[np.cos(t), np.sin(t)], np.full(24, 1 / 24)
    z, w = np.polynomial.legendre.leggauss(12)
    t = np.arange(24) * 2 * np.pi / 24
    pts = [(np.sqrt(1 - a * a) * np.cos(b), np.sqrt(1 - a * a) * np.sin(b), a) for a in z for b in t]
    return np.array(pts), np.repeat(w / 2, 24) / 24


class Field:
    """Centroid map and first-order data of an odd polynomial function on the sphere."""

    def __init__(self, n, value, grad):
        self.n, self.value, self.grad = n, value, grad
        self.nodes, self.weights = cubature(n - 1)

    def c(self, u):
        x = self.nodes @ basis(u)
        return (self.n - 1) * (self.weights * self.value(x)) @ x

    def N(self, u, x):  # derivative of the restriction to the sphere at x in direction u
        return self.grad(x) @ u

    def C(self, u):  # formula from the proof of Lemma 1, as an n x n matrix
        x = self.nodes @ basis(u)
        return -(self.n - 1) * np.einsum("k,ka,kb->ab", self.weights * self.N(u, x), x, x)

    def G(self, u, x):
        return self.value(x[None])[0] - self.c(u) @ x


def rotation(u, v, t):
    n = len(u)
    a, b = np.cos(t) - 1, np.sin(t)
    return np.eye(n) + a * (np.outer(u, u) + np.outer(v, v)) + b * (np.outer(v, u) - np.outer(u, v))


def check_lemma2():
    T3 = rng.normal(size=(4,) * 3)
    a = rng.normal(size=(5, 4))
    value = lambda x: np.einsum("abc,ka,kb,kc->k", T3, x, x, x) + ((x @ a.T) ** 5).sum(1)
    grad = lambda x: (np.einsum("abc,kb,kc->ka", T3, x, x) + np.einsum("abc,ka,kc->kb", T3, x, x)
                      + np.einsum("abc,ka,kb->kc", T3, x, x) + 5 * (x @ a.T) ** 4 @ a)
    F, worst = Field(4, value, grad), 0
    for _ in range(50):
        u = unit(rng.normal(size=4))
        x, v = (unit(rng.normal(size=3) @ basis(u)) for _ in range(2))
        h = 1e-5
        up, um = rotation(u, v, h), rotation(u, v, -h)
        numeric = (F.G(up @ u, up @ x) - F.G(um @ u, um @ x)) / (2 * h)
        formula = -(F.N(u, x[None])[0] * (x @ v) + x @ F.C(u) @ v)
        worst = max(worst, abs(numeric - formula))
    assert worst < 1e-6, worst
    print(f"1. Lemma 2, 50 random cases on S^3: largest error {worst:.1e}")


def check_cubic():
    value = lambda x: x[:, 0] * x[:, 1] * x[:, 2]
    grad = lambda x: np.c_[x[:, 1] * x[:, 2], x[:, 0] * x[:, 2], x[:, 0] * x[:, 1]]
    F, e1, e2, smallest = Field(3, value, grad), 0, 0, 9
    t = np.arange(360) * 2 * np.pi / 360
    for _ in range(50):
        u = unit(rng.normal(size=3))
        B, C = basis(u), F.C(u)
        x, dx = np.c_[np.cos(t), np.sin(t)] @ B, np.c_[-np.sin(t), np.cos(t)] @ B
        f = value(x) - x @ F.c(u)
        df = np.einsum("ka,ka->k", grad(x) - F.c(u), dx)  # L_A f for the generator of the rotations
        y = F.N(u, x)[:, None] * x + x @ C
        for v in B:  # some multiple of df makes the sum invariant under rotation by 120 degrees
            q = lambda p: p - (p + np.roll(p, 120) + np.roll(p, 240)) / 3
            assert np.abs(q(df)).max() < 1e-12
            # df is itself invariant here (its group is normalised by all rotations), so A = 0
            e1 = max(e1, np.abs(q(y @ v)).max())
        phase = np.angle(np.sum(f * np.exp(3j * t))) / 3
        top = np.array([[np.cos(phase + 2 * np.pi * k / 3), np.sin(phase + 2 * np.pi * k / 3)] for k in range(3)]) @ B
        w = F.N(u, top)[:, None] * top + top @ C
        e2 = max(e2, np.abs(w - w[0]).max())
        smallest = min(smallest, np.linalg.norm(w[0]))
    assert e1 < 1e-12 and e2 < 1e-12
    print(f"2. Cubic example on S^2: equation error {e1:.1e}, spread of N(x)x+Cx {e2:.1e}, smallest |w| {smallest:.2e}")


def group(gens):
    seen = {tuple(range(len(gens[0])))}
    todo = list(seen)
    while todo:
        g = todo.pop()
        for s in gens:
            h = tuple(s[a] for a in g)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return list(seen)


def residual(gens):
    """Relative least-squares residual of (3) for a random nu and random invariant B_i."""
    n = len(gens[0])
    m, H = n - 1, group(gens)
    X = np.linalg.eigh(np.eye(n) - 1 / n)[1][:, 1:] * np.sqrt(n / m)
    rep = {g: X[list(g)].T @ X * m / n for g in H}
    stab = [g for g in H if g[0] == 0]
    move = [next(g for g in H if g[0] == i) for i in range(n)]
    P0 = np.eye(m) - np.outer(X[0], X[0])
    M = rng.normal(size=(m, m))
    D0 = P0 @ sum(rep[g] @ (M + M.T) @ rep[g].T for g in stab) @ P0 / len(stab)  # inverse of B_0
    F0 = P0 @ sum(rep[g] for g in stab) @ P0 / len(stab)  # projection to the fixed vectors
    fixed = round(np.trace(F0))
    nu, pairs = rng.normal(size=n), list(itertools.combinations(range(m), 2))
    size, worst = len(pairs), []
    for j, k in itertools.combinations(range(n), 2):
        rows, rhs = [], []
        for i in set(range(n)) - {j, k}:
            R = rep[move[i]]
            D, Pi = R @ D0 @ R.T, np.eye(m) - np.outer(X[i], X[i])
            L = np.zeros((m, size + n * fixed))
            for p, (a, b) in enumerate(pairs):
                L[a, p], L[b, p] = X[i][b], -X[i][a]
            if fixed:
                L[:, size + i] = -np.linalg.eigh(R @ F0 @ R.T)[1][:, -1]
            rows.append(L)
            rhs.append(D @ Pi @ (-(nu[i] - nu[j]) * X[j] + (nu[i] - nu[k]) * X[k]))
        L, b = np.vstack(rows), np.concatenate(rhs)
        worst.append(np.linalg.norm(L @ np.linalg.lstsq(L, b, rcond=None)[0] - b) / np.linalg.norm(b))
    return len(H), fixed, max(worst)


def check_groups():
    cyc = lambda n: tuple((i + 1) % n for i in range(n))
    mul = lambda n, a: tuple(a * i % n for i in range(n))
    swap = lambda n: (1, 0) + tuple(range(2, n))
    print("3. Residual of (3) for a random right side (0 means solvable)")
    for name, gens, solvable in [
        ("m=2  C3", [cyc(3)], True), ("m=2  S3", [cyc(3), swap(3)], True),
        ("m=3  A4", [(1, 2, 0, 3), (0, 2, 3, 1)], False), ("m=3  S4", [cyc(4), swap(4)], False),
        ("m=4  AGL(1,5)", [cyc(5), mul(5, 2)], False), ("m=4  S5", [cyc(5), swap(5)], False),
        ("m=6  7:3, case (B)", [cyc(7), mul(7, 2)], False), ("m=6  AGL(1,7)", [cyc(7), mul(7, 3)], False),
        ("m=10 11:5, case (B)", [cyc(11), mul(11, 3)], False),
    ]:
        order, fixed, res = residual(gens)
        print(f"   {name:20s} |H|={order:<4d} fixed vectors in T_i: {fixed}  residual {res:.3f}")
        assert (res < 1e-9) == solvable


if __name__ == "__main__":
    check_lemma2()
    check_cubic()
    check_groups()
    print("All checks passed.")
