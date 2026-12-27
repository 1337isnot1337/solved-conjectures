"""Exact checks for PROOF.md (rational arithmetic, standard library only). The proof does not depend on them."""
from fractions import Fraction as F
from itertools import product


def nullspace(rows, n):
    rows = [list(map(F, r)) for r in rows]
    piv, r = [], 0
    for c in range(n):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        q = rows[r][c]
        rows[r] = [x / q for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                q = rows[i][c]
                rows[i] = [x - q * y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    out = []
    for c in range(n):
        if c not in piv:
            v = [F(0)] * n
            v[c] = F(1)
            for i, p in enumerate(piv):
                v[p] = -rows[i][c]
            out.append(v)
    return out


def mono(e, z):
    v = F(1)
    for a, b in zip(e, z):
        v *= F(b) ** a
    return v


def dmono(e, z, i):
    if e[i] == 0:
        return F(0)
    f = list(e)
    f[i] -= 1
    return e[i] * mono(f, z)


# Proposition 7: quartic forms that vanish with their gradient at the four points are even in every variable.
S = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
E4 = [e for e in product(range(5), repeat=3) if sum(e) == 4]
ns = nullspace([[dmono(e, s, i) for e in E4] for s in S for i in range(3)], len(E4))
assert len(ns) == 3
assert all(v[k] == 0 for v in ns for k, e in enumerate(E4) if any(a % 2 for a in e))
print("Proposition 7: the space has dimension 3 and all its members are even")

# Theorem 1: general position, independence of squares and fourth powers, different moduli in the relation.
L = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 3, 4)]


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))


assert all(det3(*[L[i] for i in range(4) if i != k]) for k in range(4))
E2 = [e for e in product(range(3), repeat=3) if sum(e) == 2]
assert len(nullspace([[mono(e, l) for e in E2] for l in L], 6)) == 2  # evaluation at the four points has rank 4
assert len(nullspace([[mono(e, l) for e in E4] for l in L], 15)) == 11
assert len({2, 3, 4, 1}) == 4
print("Theorem 1: the four linear forms are in general position")


# Theorem 3, case m = n: the simplex with vertices p and 2e_a - p.
def bary(t):
    n, s = len(t), sum(t)
    return [F(n - 2 + s) / (2 * (n - 1))] + [(F(x) + F(1 - s) / (n - 1)) / 2 for x in t]


for n in range(3, 13):
    p = [1] * n
    V = [p] + [[2 * (a == b) - 1 for b in range(n)] for a in range(n)]
    for j, v in enumerate(V):
        assert bary(v) == [F(i == j) for i in range(n + 1)]
    zero = bary([0] * n)
    unit = [bary([int(a == b) for b in range(n)]) for a in range(n)]
    for j in range(n + 1):
        low = -sum(abs(unit[a][j] - zero[j]) for a in range(n))  # minimum of the linear part on the cube
        assert zero[j] + low / (2 * n - 3) >= 0
print("Theorem 3: the cube is contained in (2n-3)S for n = 3..12")
