"""Finite exact certificate for upper representation caps using joint moments.
Run with python3 verify.py cap4-n7.json cap6-n7.json
"""

import functools, itertools, json, math, sys
from fractions import Fraction as F
from math import factorial as fac, comb


def rising(a, n):
    return math.prod((a + k for k in range(n)), start=F(1))


@functools.cache
def lag(n):
    return tuple(
        (-1) ** k * rising(k + F(1, 2), n - k) / fac(n - k) / fac(k)
        for k in range(n + 1)
    )


@functools.cache
def pm(a, b):
    return tuple(
        F(
            sum(comb(a, i) * comb(b, k - i) * (-1) ** (k - i) for i in range(k + 1)),
            2 ** (a + b),
        )
        for k in range(0, a + b + 1, 2)
    )


@functools.cache
def coeff(a, b, c, d):
    if a > b:
        return coeff(b, a, c, d)
    if c > d:
        return coeff(a, b, d, c)
    if (a, b) > (c, d):
        return coeff(c, d, a, b)
    t = {}
    for i, j, k, l in itertools.product(*[range(n + 1) for n in [a, b, c, d]]):
        z = lag(a)[i] * lag(b)[j] * lag(c)[k] * lag(d)[l] * fac(i + j + k + l)
        for u, g in enumerate(pm(i, j)):
            for v, h in enumerate(pm(k, l)):
                key = tuple(sorted((u, v)))
                t[key] = t.get(key, 0) + z * g * h
    return {m: g for m, g in t.items() if g}


def forms(N, D):
    # Each form is a dictionary {(symbol, *indices): rational}.
    def constant(x):
        return {("one",): F(x)}

    def single(q, *idx):
        return {(q, *idx): F(1)}

    def add(*args):
        a = {}
        for w, b in args:
            for key, c in b.items():
                a[key] = a.get(key, 0) + w * c
        return a

    def u(i, j):
        return single("u", *sorted((i, j)))

    def M(i, j):
        return single("M", *sorted((i, j)))

    def U(i):
        return single("U", i)

    def K(i, j):
        return add((1, u(i, j)), (1, M(i, j)))

    def R(i, j):
        return add((1, K(i, j)), (-2, U(i + j)))

    t = single("t")
    s = U(0)

    def jet(rows, mix, q):
        def w(i, j):
            return rising(F(1, 2), i) / fac(i) if i == j else 0

        def elem(i, j, k, l):
            c = coeff(i, l, j, k) if mix else coeff(i, j, k, l)
            dic = {(q, *a): v for a, v in c.items()}
            if mix and q == "u":
                dic[("t",)] = -w(i, j) * w(k, l)
            return dic

        return [[elem(i, j, k, l) for i, j in rows] for k, l in rows]

    rows = [(i, d - i) for d in range(N + 1) for i in range(d + 1)]
    pairs = [(i, j) for i, j in rows if i <= j]
    matrices = {}
    for q in ("u", "M"):
        matrices[q + "pure"] = jet(pairs, False, q)
        matrices[q + "mix"] = jet(rows, True, q)
    h = N // 2
    matrices["major"] = [
        [M(i, j) for i in range(h + 1)] + [U(j)] for j in range(h + 1)
    ] + [[U(i) for i in range(h + 1)] + [constant(1)]]

    def W(i, j):
        f = {("U", k): v * fac(i + j) for k, v in enumerate(pm(i, j))}
        f[("t",)] = -rising(F(1, 2), i) * rising(F(1, 2), j)
        return f

    matrices["origin"] = [[W(i, j) for i in range(N + 1)] for j in range(N + 1)]
    a = F(49, 20) if D == 4 else F(69, 20)
    lam = F(29, 5) if D == 4 else F(15, 2)
    matrices["excess"] = [
        [add((1, M(0, 0)), (-2 * a - lam, s), (1, constant(a * a)), (lam, t))]
    ]
    matrices["variance"] = [[add((1, s), (-1, t))]]
    for r, z in itertools.product(range(2), repeat=2):
        for n, A in [
            ("R", lambda i: R(0, i)),
            ("cap", lambda i: add((D - 2, U(i)), (-1, R(0, i)))),
        ]:
            h = (N - r - z) // 2

            def term(i):
                return add(*[((-1) ** k, A(i + r + k)) for k in range(z + 1)])

            matrices[f"{n}{r}{z}"] = [
                [term(i + j) for i in range(h + 1)] for j in range(h + 1)
            ]
    for r, z, l, w in itertools.product(range(2), repeat=4):
        if (r, z) > (l, w) or r + z + l + w > N:
            continue
        h = (N - r - z - l - w) // 2
        vs = [(i, j) for i in range(h + 1) for j in range(h + 1 - i)]

        def term2(i, j):
            return add(
                *[
                    ((-1) ** (a + b), R(i + r + a, j + l + b))
                    for a in range(z + 1)
                    for b in range(w + 1)
                ]
            )

        matrices[f"pairs{r}{z}{l}{w}"] = [
            [term2(i + k, j + d) for i, j in vs] for k, d in vs
        ]
    objective = add((D + 2, s), (-1, K(0, 0)))
    return objective, matrices


def verify(file):
    with open(file) as f:
        proof = json.load(f)
    N = proof["degree"]
    D = proof["cap"]
    assert D in (4, 6)
    B = proof["denominator"]
    assert type(B) is int and B > 0
    obj, mats = forms(N, D)
    for key, rect in proof["vectors"].items():
        mat = mats[key]
        n = len(mat)
        assert all(len(row) == n and all(type(x) is int for x in row) for row in rect)
        for i in range(n):
            for j in range(n):
                gram = F(sum(row[i] * row[j] for row in rect), B * B)
                for k, v in mat[i][j].items():
                    obj[k] = obj.get(k, 0) + gram * v
    assert all(type(v) is F for v in obj.values())
    c = obj.pop(("one",), 0)
    error = sum(abs(v) * D * D for v in obj.values())
    upper = c + error
    print(
        file,
        "cap",
        D,
        "degree",
        N,
        "main",
        float(c),
        "error",
        float(error),
        "upper",
        float(upper),
        "omission threshold",
        float(1 - upper / (2 * D)),
    )
    assert type(upper) is F
    assert N == 7
    assert upper < 2 * D * (F(747, 1000) if D == 4 else F(993, 1000))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    for path in sys.argv[1:] or ["cap4-n7.json", "cap6-n7.json"]:
        verify(path)
