"""Rational six-cover certificate for SIX.md. No optimization package needed."""

from functools import cache
from math import comb, isqrt

# Squared norms on labels and triples, in thousandths.
U = [0, 631, 518, 558, 491, 538, 630]
V = [0, 0, 40, 35, 109, 80, 0]
H = [1000 - x - y for x, y in zip(U, V)]
Q = 10**8
K = 4285 * Q // 10000
T = 985 * Q // 1000
ROOT = 1414 * Q // 1000


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def up(a, b):
    return -(-a // b)


def root(a, b):
    return isqrt(a * Q * Q // b)


def price(a, b):
    return 6 if a == 1 else b   # in sixths


@cache
def params(a, b, d):
    common = comb(d, 2) * (6 - a - b + d) + d * (a - d) * (b - d)
    total = comb(a, 2) * comb(b, 2) * (6 - a) * (6 - b)
    g = d * root(U[a] * U[b], a * b * 10**6)
    if total:
        g += common * root(V[a] * V[b], total * 10**6)
    g_hi = g + d + common
    cost = (Q - g_hi) * Q // (1 + root(H[a] * H[b], 10**6))
    den = ROOT * root(H[a] * H[b] * price(a, b) * price(b, a), 36 * 10**6) // Q
    require(g >= Q - 2 * K and cost * T**2 >= Q**3, (a, b, d, g, cost))
    return g, den, cost


@cache
def numerator(edge, s):
    g = params(*edge)[0]
    # p=(1+s)/2 and f=max(p,1.414-2.38(1-p)).
    p = (Q + s) // 2
    f = max(100 * p, 100 * ROOT - 238 * (Q - p))
    return max(0, 100 * (p - K) * Q - g * f)


@cache
def demand(edge, s):
    return up(numerator(edge, s), 100 * params(*edge)[1])


def tilt(a, b):
    if a == 2 and b >= 3:
        return T, Q
    if a >= 3 and b == 2:
        return Q, T
    return 1, 1


@cache
def bounds(edge, lo, hi, other_lo):
    # Both endpoints of the score interval are even multiples of 1/Q.
    r = demand(edge, hi)
    a, b, _ = edge
    u, v = tilt(a, b)
    mean = (lo + other_lo) // 2
    small = up(2 * r**2 * max(u, v)**2, (Q + min(lo, mean)) * v**2)
    factor = 1 + root(2 * (Q + hi), Q + min(hi, (hi + other_lo) // 2))
    large = up(u * r * factor, v * Q)
    lower = u * numerator(edge, lo) * ROOT // (v * Q * 100 * params(*edge)[1])
    slack = max(0, min(Q + lo - large, 3 * lower // 2))
    return small, large, slack


def box(e, f, cost, s0, s1, t0, t1):
    global boxes
    boxes += 1
    a, b, r = bounds(e, s0, s1, t0)
    x, y, u = bounds(f, t0, t1, s0)
    pay = cost * ((s0 + t0) // 2) // Q
    if max(a*x, b*x, a*y) > pay**2:
        return None
    if b*y <= pay**2:
        return 0
    z = isqrt(r*u)
    if not z:
        return None
    return up((isqrt(b*y) + 1 - pay) * 1000, z)


@cache
def comparison(e, f, overlap):
    cost = params(e[1], f[1], overlap)[2]
    # A coarse sample only sets the stopping threshold for subdivision.
    sample = range(Q//10, Q+1, Q//10)
    target = max(box(e, f, cost, s, s, t, t) or 0 for s in sample for t in sample)
    target += 10 if target else 0
    stack = [(Q//25, Q, Q//25, Q)]
    result = 0
    while stack:
        s0, s1, t0, t1 = stack.pop()
        z = box(e, f, cost, s0, s1, t0, t1)
        if z is not None and (z <= target or s1 - s0 <= 10000):
            result = max(result, z)
            continue
        require(s1 - s0 > 10, (e, f, overlap, s0, s1, t0, t1))
        s = 2 * ((s0 + s1) // 4)
        t = 2 * ((t0 + t1) // 4)
        stack.extend((i, j, k, l) for i, j in ((s0, s), (s, s1))
                     for k, l in ((t0, t), (t, t1)))
    require(result <= 666, (e, f, overlap, result))
    return result


def edge(i, j):
    return i.bit_count(), j.bit_count(), (i & j).bit_count()


def check_center(a, label):
    i = (1 << a) - 1
    js = [j for j in range(1, 64) if j != i and i & j and (j >> label) & 1
          and demand(edge(i, j), Q)]
    matrix = [[0] * len(js) for j in js]
    for h, j in enumerate(js):
        for k, l in enumerate(js[:h]):
            e, f = sorted((edge(i, j), edge(i, l)))
            matrix[h][k] = matrix[k][h] = comparison(e, f, (j & l).bit_count())
    v = [1000] * len(js)
    for step in range(80):
        w = [sum(x*y for x, y in zip(row, v)) for row in matrix]
        if all(z <= 1000 * t for z, t in zip(w, v)):
            print('center', a, 'label', label, 'neighbors', len(js), 'steps', step,
                  'boxes', boxes, flush=True)
            return
        v = [1000 + up(z, 1000) for z in w]
    raise ArithmeticError((a, label, v))


if __name__ == '__main__':
    boxes = 0
    types = {edge(i, j) for i in range(1, 64) for j in range(1, 64) if i != j and i & j}
    for e in sorted(types):
        s = 2 * Q // 5
        r = demand(e, s)
        require(not demand(e, 0) and not demand(e, Q // 25), e)
        require(2 * r**2 <= s * (Q + s) and demand(e, Q) <= Q, e)
        require(numerator(e, s) <= numerator(e, Q), e)
    print(len(types), 'ordered edge patterns checked', flush=True)
    for a in range(1, 7):
        check_center(a, 0)
        if 1 < a < 6:
            check_center(a, a)
    print(comparison.cache_info().currsize, 'comparisons checked')
