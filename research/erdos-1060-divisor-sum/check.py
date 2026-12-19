"""Supplementary checks of the adaptive chain argument. Run with python3 -B check.py."""
from collections import defaultdict
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt, prod

getcontext().prec = 55
t = (D(1) / 2).sqrt()
a = -t.ln()
b = (t + t*t).ln() / 2
gamma = b * (1 - (-2*b).exp())
s = D("0.73")
tol = D("1e-45")


def log_bounds(x):
    """Upper and lower rational bounds for log(x), x >= 1."""
    assert x >= 1
    v = (x - 1) / (x + 1)
    partial = 2 * sum(v**i / i for i in range(1, 51, 2))
    return partial, partial + 2*v**51 / (51*(1-v*v))


def constants():
    one = Q(1)
    u = Q(73, 100)
    lo = Q(isqrt(10**32 // 2), 10**16)
    hi = lo + Q(1, 10**16)
    assert lo*lo < one/2 < hi*hi
    assert u**3 + u**5/(1-u**4) < lo
    assert u**5/(1-u**3) < one/2 and u*u < lo
    assert (lo + one/2)**3 > 1 + hi
    al, ah = (v/2 for v in log_bounds(Q(2)))
    bl = log_bounds(lo + one/2)[0] / 2
    bh = log_bounds(hi + one/2)[1] / 2
    gl = bl * (1 - 1/(lo + one/2))
    gh = bh * (1 - 1/(hi + one/2))
    assert 0 < gl < gh < Q(1, 50) and bh < one/10
    assert al > Q(101, 100)*gh
    assert hi/(1 - Q(101, 100)*gh) < u  # exp(x) <= 1/(1-x)
    low, high = al/2+bl-gh/4, ah/2+bh-gl/4
    assert Q("0.26336318015041") < low < high < Q("0.26336318015042")
    print("rational coefficient bracket passed:", float(low), float(high))


def chain_law(d):
    """Stop masses, with the root retained independently, as in Section 2."""
    if d <= 1:
        return {tuple(range(d+1)): D(1)}  # store exponents = indices minus one
    r = (-b*d).exp()
    paths, masses = {1: ()}, {1: D(1)}
    for i in range(2, d+2):
        parent = next(j for j in range(1, i) if i % j == 0
                      and all((i//j) % k for k in range(2, isqrt(i//j)+1)))
        paths[i] = paths[parent] + (i-1,)
        masses[i] = r * (t if parent == 1 else s)**(i-1)
        masses[parent] -= masses[i]
    law = defaultdict(D)
    for i, m in masses.items():
        assert m >= -tol
        if m <= 0:
            continue
        law[(0,) + paths[i]] += m*r
        law[paths[i] or (0,)] += m*(1-r)
    assert abs(sum(law.values())-1) < tol
    return law


def sigma(p, e):
    return (p**(e+1) - 1) // (p-1)


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def example(primes, k, z):
    assert all(p > z and all(p % j for j in range(2, isqrt(p)+1)) for p in primes)
    assert prod(Q(p, p-1) for p in primes) <= 4
    x = {p: valuation(k, p) for p in primes}
    assert prod(p**x[p] for p in primes) == k
    M = k * prod(sigma(p, x[p]) for p in primes)
    caps = {p: valuation(M, p) for p in primes}
    rows = list(product(*(range(caps[p]+1) for p in primes)))
    solutions = {r for r in rows if prod(p**e*sigma(p, e)
                                         for p, e in zip(primes, r)) == M}
    w = {p: D(p).ln() / D(z).ln() for p in primes}
    budget = sum(w[p]*caps[p] for p in primes)
    orders = 0
    for order in permutations(primes):
        covered = defaultdict(D)
        def walk(pos, left, prob, remaining):
            if not remaining:
                return
            if pos == len(order):
                assert len(remaining) == 1
                covered[next(iter(remaining))] += prob
                return
            p = order[pos]
            for c, mass in chain_law(left[p]).items():
                selected = {r for r in remaining if r[primes.index(p)] in c}
                if not selected:
                    continue
                future = {q: left[q] - valuation(sigma(p, min(c)), q)
                          for q in order[pos+1:]}
                assert all(r[primes.index(q)] <= d for q, d in future.items()
                           for r in selected)
                walk(pos+1, future, prob*mass, selected)
        walk(0, caps, D(1), solutions)
        assert covered.keys() == solutions and sum(covered.values()) <= 1+tol
        if z >= 100:
            for r in solutions:
                e = dict(zip(primes, r))
                E = sum(w[p]*e[p] for p in primes)
                F = sum(w[q]*valuation(sigma(p, e[p]), q) for i, p in enumerate(order)
                        for q in order[i+1:])
                assert covered[r]+tol >= (-a*E-b*budget+gamma*F).exp()
        orders += 1
    print("M =", M, "solutions =", sorted(solutions), "orders =", orders)
    return solutions


if __name__ == "__main__":
    constants()
    for d in range(65):
        law = chain_law(d)
        for c in law:
            assert all((y+1) % (x+1) == 0 for x, y in zip(c, c[1:]))
        for e in range(d+1):
            for W in (D(0), D("1.01")*e):
                # Use only the forced contribution when the minimum is e.
                left = sum(m*((b*W).exp() if min(c) == e else 1)
                           for c, m in law.items() if e in c)
                assert left+tol >= (-a*e-b*d+gamma*W).exp()
    print("caps 0 to 64 and endpoint checks passed")
    assert len(example((3, 5, 7, 13), 315, 2)) >= 2
    example((101, 1009, 2017, 10303), 101**2*1009*2017*10303, 100)
