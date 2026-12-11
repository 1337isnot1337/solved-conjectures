"""Finite checks for the fixed-degree Moore gap proofs. Python standard library."""
from itertools import combinations
from math import atan2, cos, pi, sin, sqrt


def matrix(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def eye(n):
    return matrix(n, lambda i, j: int(i == j))


def lin(*terms):
    return [[sum(a * x for (a, _), x in zip(terms, entries))
             for entries in zip(*rows)] for rows in zip(*(m for a, m in terms))]


def mul(a, b):
    cols = tuple(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def walk(a, h):
    z = sum(a[0]) - 1
    p = [eye(len(a)), a]
    for _ in range(2, h+1):
        p.append(lin((1, mul(a, p[-1])), (-z, p[-2])))
    return p


def residual(a, h, case, part=0):
    n, d = len(a), sum(a[0])
    assert all(sum(row) == d for row in a) and a == list(map(list, zip(*a)))
    p = walk(a, h)
    t = sum((d-1)**i for i in range(h))
    j = matrix(n, lambda i, k: 1)
    if case == "even":
        e = lin((d, j), (-d, p[h-1]), (-1, mul(a, p[h-1])))
        total = d*(n-2*t)
        assert trace(mul(p[h-1], p[h-1])) == n*t
    elif case == "bipartite":
        block = matrix(n, lambda i, k: int((part(i) ^ part(k)) == (h-1) % 2))
        e = lin((1, p[h-1]), (-1, block))
        total = t-n//2
    else:
        sign = 1 if case == "odd" else -1
        e = lin((sign, j), (-sign, p[h]), (-sign, p[h-1]))
        total = sign*(n-1-d*t)
    assert all(min(row) >= 0 and sum(row) == total for row in e)
    assert mul(a, e) == mul(e, a)


def tensor(a, b):
    r = range(len(b))
    return [[x*y for x in row for y in b[i]] for row in a for i in r]


def model(a):
    # Blocks are distance polynomials, with noncommuting coefficient matrices.
    n = len(a)
    s = [[0, 1, 0], [1, 1, 0], [0, 0, 0]]
    t = [[0, 0, 2], [0, 0, 1], [2, 1, 0]]
    assert mul(s, t) != mul(t, s)
    e = lin((1, tensor(eye(n), s)), (1, tensor(a, t)))
    adj = tensor(a, eye(3))
    assert mul(adj, e) == mul(e, adj)
    q, coeff = eye(3*n), [eye(3)]
    powers = [eye(n)]
    for _ in range(6):
        powers.append(mul(a, powers[-1]))
    for k in range(5):
        for j in range(3):
            assert trace(mul(tensor(powers[j], eye(3)), q)) == sum(
                trace(c)*trace(powers[j+i]) for i, c in enumerate(coeff))
        q = mul(q, e)
        zero = matrix(3, lambda i, j: 0)
        coeff = [lin((1, mul(c, s)), (1, mul(b, t)))
                 for c, b in zip(coeff+[zero], [zero]+coeff)]


def mesh(d, s, b):
    z = d-1
    vecs = []
    for i in range(1, s+1):
        lo, hi = 0.0, pi
        for _ in range(62):
            u = (lo+hi)/2
            phase = (s+1)*u + atan2(-b*sin(u), sqrt(z)+b*cos(u))
            if phase < i*pi:
                lo = u
            else:
                hi = u
        vec = [sin((j+1)*u)/sin(u) for j in range(s)]
        assert abs(sqrt(z)*sin((s+1)*u) + b*sin(s*u)) < 1e-11
        scale = sum(v*v for v in vec)
        exact = s/2 - sin(s*u)*cos((s+1)*u)/(2*sin(u))
        assert abs(scale*sin(u)**2-exact) < 1e-10
        vecs.append([v/sqrt(scale) for v in vec])
    assert all(abs(sum(x*y for x, y in zip(u, v))) < 1e-11
               for u, v in combinations(vecs, 2))


if __name__ == "__main__":
    pairs = list(map(set, combinations(range(5), 2)))
    petersen = matrix(10, lambda i, j: int(pairs[i].isdisjoint(pairs[j])))
    cube = matrix(8, lambda i, j: int((i ^ j).bit_count() == 1))
    heawood = matrix(14, lambda i, j: int((i//7 != j//7) and
                                          (max(i, j)-min(i, j)) % 7 in {0, 1, 3}))
    residual(petersen, 2, "odd")
    residual(petersen, 2, "diameter")
    residual(petersen, 2, "even")
    residual(cube, 2, "even")
    residual(cube, 3, "diameter")
    residual(cube, 3, "bipartite", lambda i: i.bit_count() % 2)
    residual(heawood, 3, "even")
    residual(heawood, 3, "bipartite", lambda i: i//7)
    model(petersen)
    for d in (3, 4, 10, 26):
        for s in (2, 9, 32, 61):
            for b in (0, 1):
                mesh(d, s, b)
    print("8 error matrices and 15 mixed traces exact. 32 interpolation grids checked.")
