"""Expand the first three steps (P, N) -> (3P + N, P + N) of COMPOSITION.md.

A monomial is the bitmask of its variables, so multiplication reduces x*x = x.
"""
from collections import defaultdict


def require(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + message)


def mul(a, b):
    out = defaultdict(int)
    for x, p in a.items():
        for y, q in b.items():
            out[x | y] += p * q
    return {k: v for k, v in out.items() if v}


def combine(*terms):
    out = defaultdict(int)
    for c, t in terms:
        for k, v in t.items():
            out[k] += c * v
    return {k: v for k, v in out.items() if v}


def step(phi, P, N):
    full = (1 << P) - 1
    f1, f2 = phi, {k << P: v for k, v in phi.items()}
    Z1, Z2 = full << 2 * P, full << 2 * P + N
    z1, z2, z12 = {Z1: 1}, {Z2: 1}, {Z1 | Z2: 1}
    c12 = {full | full << P: 1}
    return combine((1, {0: 1}), (-1, z12), (-1, f1), (1, mul(z1, f1)),
                   (-1, f2), (1, mul(z2, f2)), (1, mul(f1, f2)),
                   (-1, c12), (1, mul(z12, c12)))


def check(phi, P, N, square):
    require(phi[(1 << P) - 1] == 1, "full coefficient")
    require(sum(phi.values()) == 0, "value at the all-ones point")
    require(max(k.bit_count() for k, v in phi.items() if v < 0) == N, "negative degree")
    if square:
        require(mul(phi, phi) == phi, "F*F = F")
    print((P, N), "terms", len(phi), "ratio %.5f" % (P / N), "F*F=F" if square else "")


phi, P, N = {0: 1, 1: -1, 2: -1, 3: 1}, 2, 1
check(phi, P, N, True)
for i in range(3):
    phi, P, N = step(phi, P, N), 3 * P + N, P + N
    check(phi, P, N, i < 2)
