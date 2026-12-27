"""Exact rational checks for ROUND.md on random single edges (illustrations, not proofs).
In the coordinates of the planes, an edge with coefficients b_i and vectors gamma_ij (i before j) has
Gram matrix G = (A_i^T A_k) = (diag(b_i I_2) - sum_j b_j gamma_j gamma_j^T)^(-1).
1. rank(G_ii - I/b_i) = dim span{gamma_ij : j}, and this matrix is positive semidefinite.
2. Deleting a sink s keeps the other b_i and gamma_ij, with the metric changed by b_s c_s c_s^T.
3. sum over compatible orders of prod 1/rho_k is at least e(E)/r!, with equality to 1 if no span has dimension 2.
4. e(E) >= r!/prod a_i, where a_i counts i and its direct and indirect dependents."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import random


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


def gram(E, b, g):
    """Gram matrix of the planes in E, or None if the data do not give an edge."""
    pos = {i: k for k, i in enumerate(E)}
    n = 2 * len(E)
    M = [[F(0)] * n for _ in range(n)]
    for j in E:
        v = [F(0)] * n
        for i in E:
            for a in (0, 1):
                v[2 * pos[i] + a] = g[i, j][a]
        for x in range(n):
            for y in range(n):
                M[x][y] -= b[j] * v[x] * v[y]
        for a in (0, 1):
            M[2 * pos[j] + a][2 * pos[j] + a] += b[j]
    return inverse(M) if positive(M) else None


def span(vs):
    vs = [v for v in vs if any(v)]
    if not vs:
        return 0
    return 2 if any(vs[0][0] * v[1] != vs[0][1] * v[0] for v in vs) else 1


def main():
    random.seed(5)
    edges = stages = nonsink_round = full = isotropic = 0
    while edges < 400:
        r = random.randint(2, 5)
        E = tuple(range(r))
        sparse = random.random() < .5
        b = {i: F(random.randint(1, 6), random.randint(1, 3)) for i in E}
        g = {(i, j): (F(0), F(0)) for i in E for j in E}
        for i in E:
            later = [j for j in E if j > i]
            if len(later) > 1 and random.random() < .4:      # two perpendicular dependents of equal size
                j, k = random.sample(later, 2)
                x, y = F(random.randint(1, 3), 5), F(random.randint(0, 3), 5)
                g[i, j], g[i, k] = (x, y), (-y, x)
                b[k] = b[j]
            else:
                for j in later if not sparse else later[:1]:
                    if random.random() < .6:
                        g[i, j] = (F(random.randint(-3, 3), 5), F(random.randint(-3, 3), 5))
        if gram(E, b, g) is None:
            continue
        edges += 1
        dep = {i: {j for j in E if any(g[i, j])} for i in E}

        @lru_cache(None)
        def visit(rest):
            nonlocal stages, nonsink_round
            if not rest:
                return F(1), 1
            stages += 1
            G = gram(rest, b, g)
            assert G is not None
            ready, sinks = [], []
            for k, i in enumerate(rest):
                R = [[G[2 * k + x][2 * k + y] - (1 / b[i] if x == y else 0) for y in (0, 1)] for x in (0, 1)]
                det = R[0][0] * R[1][1] - R[0][1] ** 2
                assert R[0][0] >= 0 and R[1][1] >= 0 and det >= 0
                rank = 0 if not any(map(any, R)) else 1 if det == 0 else 2
                assert rank == span([g[i, j] for j in rest])
                if R[0][0] == R[1][1] and R[0][1] == 0:
                    ready.append(i)
                if not dep[i] & set(rest):
                    sinks.append(i)
                    assert rank == 0
            assert set(sinks) <= set(ready) and sinks
            nonsink_round += len(ready) - len(sinks)
            sub = [visit(tuple(i for i in rest if i != s)) for s in sinks]
            return sum(x for x, _ in sub) / len(ready), sum(e for _, e in sub)

        eta, ext = visit(E)
        assert F(ext, factorial(r)) <= eta <= 1
        if all(span([g[i, j] for j in E]) < 2 for i in E):
            full += 1
            assert eta == 1
        if eta < 1:
            isotropic += 1
        prod = 1
        for i in E:
            up, todo = {i}, [i]
            while todo:
                for j in dep[todo.pop()] - up:
                    up.add(j)
                    todo.append(j)
            prod *= len(up)
        assert ext * prod >= factorial(r)
    print(f"{edges} edges, {stages} stages: all checks pass. "
          f"{full} edges have every span of dimension at most one, {isotropic} have eta < 1, "
          f"{nonsink_round} round factors are not sinks.")


if __name__ == "__main__":
    main()
