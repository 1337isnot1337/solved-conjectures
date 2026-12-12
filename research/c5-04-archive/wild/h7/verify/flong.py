"""Bound missed components using exact marked-block moments."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, perm, prod

N = 37
T = 10
W = 666
P1 = F(T, comb(N, 3))
P2 = P1*F(T-1, comb(N-3, 3))

# Columns h, y, h(h-1), 2hy, y(y-1) in units of 10^(-8).
MOMENTS = [
    (-91371605, -62637972, 32033936, 31318986, 0),
    (-94688280, -69178165, 37599042, 34589082, 0),
    (-91818995, -89737458, 40635343, 32363792, 27947607),
    (-91684303, -91483467, 41492779, 32598845, 30476263),
    (-95078125, -92067300, 45078125, 36746062, 31250001),
    (-88208873, -93333322, 38208873, 23333331, 109002420),
    (-100000000, 0, 50000000, 0, 0),
    (-100000000, 0, 50000000, 0, 0),
]
MULT = 10**8 * 37*618*617
INEQ = (8362579, 3404982, 4203866, 36139429, 6993169, 71815, 45567833, 1137640)
EQ = (363509, -31578, 10184542, -20154701)


def complete(g, u):
    if g > u or (u-g) % 2:
        return 0
    return perm(u, g)*prod(range(1, u-g, 2))


@cache
def components(s):
    from marked_components import connected, signatures

    cells, cases = signatures(s)
    result = {}
    for sig, ends in cases:
        groups = [1 << i for i in range(s+1)]
        for c, (a, b) in zip(sig, cells):
            if c:
                merged = groups[a] | groups[b]
                groups = [merged if k & merged else k for k in groups]
        joined = {k: sum(e for g, e in zip(groups, ends) if g == k) for k in groups}
        den = complete(sum(ends), N-3*s)
        row = defaultdict(F)
        for j in range(3, T+1):
            for mask in range(j % 2, 2**(s+1), 2):
                i = mask.bit_count()-j % 2
                if j-i > T-s or any(k & mask and k & mask != k for k in joined):
                    continue
                inside = tuple(sorted(e for k, e in joined.items() if k & mask))
                internal = comb(T-s, j-i)*connected(j-i, inside, True)
                outside = complete(sum(ends)-sum(inside), N-3*s-3*(j-i))
                row[j, i] += F(internal*outside, den)
        result[sig] = row
    return result


def counts(m, root, inner):
    if root and inner:
        return W
    if root or inner:
        return 3*m-W
    return 31*m+W


def labeled(q):
    z = N-q
    base = W-54*z+3*comb(z, 2)
    lo = max(0, q*max(0, q-19), comb(q, 2)-z*(q//2), base-z*((z-1)//2))
    hi = min(q*((q-1)//2), base, comb(q, 2)-z*max(0, q-18))
    return lo, hi


def region(m, q):
    lo, hi = labeled(q)
    return (max(0, (lo+2)//3, lo-W+m, m-54*(N-q)),
            min(comb(q, 3), hi, m-(W-hi+2)//3))


def moments(j, v):
    q = N-3*j
    t = T-j
    mu = F(t*v, comb(q, 3))
    g = min(9*v, 12*v-3*labeled(q)[0])
    disjoint = max(0, v*(v-1)-F(9*v*v, 2*(q-1))-F((q-6)*g, 4))
    return mu, F(t*(t-1), comb(q, 3)*comb(q-3, 3))*disjoint


def constants(j, prices, table):
    a, b, c, d, e = prices
    assert e >= 0
    out = {}
    for v, (lo, hi) in enumerate(table):
        if lo > hi:
            continue
        mu, second = moments(j, v)
        out[v] = ceil(10**12*max((F(hi, 10**8) if h == 0 else 0)
                     - a*h-b*mu-c*h*(h-1)-2*d*h*mu-e*second for h in range(j+1)))
    return out


def linear(weights, row):
    assert len(weights) == len(row)
    return sum(w*x for w, x in zip(weights, row))


def signature_price(sig):
    _, r, s, i, u, k = sig
    A, B = (r, i), (s, k)
    flag = A == (0, 0)
    inner = A == (0, 1)
    root = A == (1, 0)
    values = (
        flag*comb(u, 2), flag*(B == (1, 1)),
        inner*u, inner*u*s, inner*(B == (0, 1)),
        root*u, root*comb(u, 2), root*(B == (0, 1)),
    )
    identities = 37*r-3, 37*u-9, inner-root, r*i
    return F(linear(INEQ, values)+linear(EQ, identities), MULT)


def price_rhs(m):
    x, y = 31*m+W, 3*m-W
    caps = (9*x, 15*x, 54*y, 3*y, 32*y, 108*y, 3*y, 32*y)
    return F(linear(INEQ, caps)+EQ[-1]*(513*m-W), MULT)


def excess(prices):
    assert min(INEQ) >= 0
    score = {}
    for sig, row in components(2).items():
        score[sig] = P2*sum(c*row[j, 2]+d*row[j, 1]+e*row[j, 0]
                            for j, (a, b, c, d, e) in enumerate(prices, 3))
        score[sig] -= signature_price(sig)
    return max(F(0), max((val+score[0, s, r, k, u, i])/2
                         for (_, r, s, i, u, k), val in score.items()))


def long_bounds(tables):
    prices = [[F(p, 10**8) for p in row] for row in MOMENTS]
    extra = excess(prices)
    baseline = next(iter(components(0).values()))
    first = components(1)
    envelopes = [constants(j, price, tables[N-3*j]) for j, price in enumerate(prices, 3)]
    def fixed(m):
        total = price_rhs(m)
        for j, (a, b, _, _, _) in enumerate(prices, 3):
            for (_, r, i), row in first.items():
                total += P1*counts(m, r, i)*(a*row[j, 1]+b*row[j, 0])
        return total
    base = fixed(0)
    step = fixed(1)-base
    result = {}
    for m in range(222, 667):
        total = base+step*m+extra*(N*m*(m+8)-9*m*m)
        for j, env in enumerate(envelopes, 3):
            lo, hi = region(m, N-3*j)
            const = max(x for v, x in env.items() if lo <= v <= hi)
            total += N*baseline[j, 0]*F(const, 10**12)
        result[m] = ceil(10**12*total)
    return result

