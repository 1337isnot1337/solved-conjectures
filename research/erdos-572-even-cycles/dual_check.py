"""Direct checks for the leading-power obstruction. Requires odd_check.py."""

from itertools import product
from math import comb, prod

from odd_check import Field


def digits(n, f):
    return [(n // f.p**i) % f.p for i in range(f.m)]


def value(ds, p):
    return sum(a * p**i for i, a in enumerate(ds))


def options(n, k, p):
    """Weight-preserving pairs of positive exponents."""
    for js in product(*(range(max(0, b-a), min(b, a)+1) for a, b in zip(n, k))):
        h = [b-j for b, j in zip(k, js)]
        if any(js) and any(h):
            coef = prod(comb(a, j) * comb(a, r) for a, j, r in zip(n, js, h))
            yield value(js, p), value(h, p), coef % p


def setup(f):
    mul, sub = f.mul, f.sub
    squares = {mul[x][x] for x in f.F}
    c = next(x for x in f.F if x not in squares)
    paths = []
    for s in range(1, f.q):
        t = mul[c][f.inv[s]]
        tau = mul[f.neg[t]][f.inv[sub[s][t]]]
        paths.append((s, t, tau))

    def model(e):
        # Directly use the increments in the two directions for a(Y)=Y.
        vals = []
        for s, t, tau in paths:
            z = f.power(tau, e)
            vals.append(f.add[mul[s][z]][mul[t][sub[1][z]]])
        return vals

    return c, [[]] + [model(j) for j in range(1, f.q)]


def pairing(f, v, w):
    s = t = z = 0
    for x, y in zip(v, w):
        s, t, z = f.add[s][x], f.add[t][y], f.add[z][f.mul[x][y]]
    return f.add[z][f.mul[s][t]]


def direct(f, n, k, table):
    v = 0
    for j, h, coeff in options(n, k, f.p):
        v = f.add[v][f.mul[coeff][pairing(f, table[j], table[h])]]
    return v


def check(f):
    p, q = f.p, f.q
    d, half = (p-1)//2, (q-1)//2
    c, table = setup(f)
    tested = secondary = 0
    for N in range(1, q):
        n = digits(N, f)
        if max(n) <= d+1 and sum(x > d for x in n) < 2:
            continue
        tested += 1
        k = [max(0, 2*x-p+1) for x in n]
        K = value(k, p)
        b = prod(comb(x, y) for x, y in zip(n, k))
        expected = f.mul[c][(-2*b*(1 + 2*comb(half, K-1))) % p]
        actual = direct(f, n, k, table)
        assert expected == actual, (q, N, K, expected, actual)
        if actual:
            continue
        secondary += 1
        i = next((j for j in range(1, f.m) if n[j] > d), 0)
        for h in range(n[i]+1, p):
            k[i] = h
            if direct(f, n, k, table):
                break
        else:
            raise AssertionError((q, N, i))
    print(f"q={q} verified {tested} leading powers, {secondary} needed a larger split")
    if p == 3:
        for i in range(1, f.m):
            P = p**i
            n = digits(2+P, f)
            k = digits(2+2*P, f)
            expected = f.mul[c][comb(half+1, half-P) % p]
            assert direct(f, n, k, table) == expected != 0
        print(f"q={q} checked {f.m-1} characteristic-three mixed identities")


if __name__ == "__main__":
    for prime in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        check(Field(prime, [0, 1]))
    for prime, mod in ((3, [1, 0, 1]), (3, [1, -1, 0, 1]),
                       (3, [-1, 1, 0, 0, 1]), (5, [2, 0, 1]),
                       (7, [1, 0, 1]), (11, [1, 0, 1]), (13, [2, 0, 1])):
        check(Field(prime, mod))
