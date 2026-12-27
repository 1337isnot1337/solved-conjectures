"""Checks for FULL.md. Usage: python3 check_full.py (needs check_ranking.py in the same folder)
Exact rational arithmetic on random pinned edges, in the coordinates of the planes (G is the Gram matrix):
  Lemma 5: b_i^{-1} I = A_i^T T'^{-1} A_i, where T' uses only the centers after i with their coefficients.
  Lemma 6: a vector e that is perpendicular to all planes of an edge but U_j is perpendicular to c_j. If it is
           perpendicular to all centers, it lies in U_j. If i is the only blocker on an edge containing it, i is counted.
Floating point: Lemma 7 on a grid, and the two scalar facts used in its proof."""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from check_ranking import inverse, outer, sample, span


def mul(M, v):
    return [sum(a * b for a, b in zip(row, v) if a and b) for row in M]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def exact():
    random.seed(21)
    edges = labels = single = several = 0
    while edges < 250:
        s = sample("pinned")
        if s is None:
            continue
        edges += 1
        b, g, _, _, N = s                 # N = G^{-1} = Gram form of the dual coordinates
        r, n = len(b), 2 * len(b)
        G = inverse(N)
        for i in range(r):
            labels += 1
            # In plane coordinates T' has the matrix M = N + sum_{j > i} b_j g_j g_j^T, and A_i^T T'^{-1} A_i is block i of M^{-1}.
            M = [row[:] for row in N]
            for j in range(i + 1, r):
                outer(M, b[j], g[j])
            inv = inverse(M)
            for x in (0, 1):
                for y in (0, 1):
                    assert inv[2 * i + x][2 * i + y] == (1 / b[i] if x == y else 0)
            # e with inner products v with A_i and 0 with all other planes: coordinates N (0,..,v,..,0)
            for v in ((F(1), F(0)), (F(0), F(1)), (F(random.randint(-3, 3)), F(random.randint(1, 3)))):
                w = [F(0)] * n
                w[2 * i:2 * i + 2] = v
                e = mul(N, w)
                assert all(x == y for x, y in zip(mul(G, e), w))
                assert dot(w, g[i]) == 0                       # c_i is perpendicular to e
                seen = [j for j in range(r) if dot(w, g[j])]   # labels whose center is not perpendicular to e
                if seen:
                    several += 1
                else:
                    single += 1
                    assert not any(x for k, x in enumerate(e) if k // 2 != i)
                    assert span([g[j][2 * i:2 * i + 2] for j in range(r)]) < 2
    print(f"exact part: {edges} edges, {labels} labels, {single} directions with one blocker, "
          f"{several} with more: all checks pass")


def scalar():
    C, bad, worst = math.e / (math.e - 1), 0, 0.0
    for a in range(1, 1000):
        t = a / 1000
        left = (1 - t) * math.log(1 / (1 - t))
        for c in range(0, 1001):
            x = c / 1000
            if x == 0 or math.log(x) < t * x - 1:
                worst = max(worst, left / (C * t * (1 - x)))
                bad += left > C * t * (1 - x) * (1 + 1e-12)
    S = lambda u: (-math.log(1 - u) - u) / (1 - u)
    q = [S(u / 1000) / (u / 1000) ** 2 for u in range(20, 633)]
    assert bad == 0 and all(x < y for x, y in zip(q, q[1:])) and abs(S(1 / C) - 1) < 1e-12
    assert all(math.log(1000 / k) <= (1000 / k) ** .5 - (k / 1000) ** .5 for k in range(1, 1000))
    print(f"scalar part: Lemma 7 holds on the grid, largest ratio {worst:.4f}")


if __name__ == "__main__":
    exact()
    scalar()
