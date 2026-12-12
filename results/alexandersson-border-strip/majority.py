"""Exact bounds on the compact parameter region in MAJORITY.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod

from check import partitions, require, strips
from edge import lower


@cache
def horizontal(shape):
    """All shapes after deleting a horizontal strip, including the empty strip."""
    ranges = [range(low, high+1) for high, low in zip(shape, shape[1:]+(0,))]
    return [tuple(x for x in rows if x) for rows in product(*ranges)]


def actual(sigma, pi):
    """Count original paths with the indicated horizontal-strip deletion."""
    s = sum(pi)
    return sum(strips((s-sum(tau),)+tau, pi, False)
               for tau in horizontal(sigma) if s-sum(tau) >= sigma[0])


@cache
def initial(sigma, marked):
    return sum(lower(tau, sum(tau)-sum(marked), marked, False)
               for tau in horizontal(sigma) if sum(tau) >= sum(marked))


@cache
def subsets(pi, u):
    if not pi:
        return {(): 1}
    out = Counter(subsets(pi[:-1], u))
    if pi[-1] <= u:
        for q, v in subsets(pi[:-1], u-pi[-1]).items():
            out[q+(pi[-1],)] += v
    return out


@cache
def data(sigma):
    u = sum(sigma)
    correction = Counter()
    marked = {(): initial(sigma, ())}
    for s in range(2, 17):
        for pi in partitions(s, u):
            if pi[-1] == 1:
                continue
            if s <= u:
                marked[pi] = initial(sigma, pi)
            b = actual(sigma, pi)
            aux = sum(v*initial(sigma, q) for q, v in subsets(pi, u).items())
            require(0 <= b <= aux, (sigma, pi))
            correction[s] += aux-b if (s-len(pi)) % 2 else b
    return marked, correction, strips(sigma, (1,)*u, False)


@cache
def small(u, upper):
    """All positive-sign auxiliary terms, omitting the empty weight."""
    values = []
    for sigma in partitions(u, u):
        marked, correction, f = data(sigma)
        total = F(0)
        for parity in (0, 1):
            z = {j: (-1)**(parity*(j-1))*upper**j for j in range(2, u+1)}
            prefactor = 1/prod(1-v for v in z.values())
            ratio = {j: v/(1-v) for j, v in z.items()}
            total += prefactor*sum(m*prod(ratio[j] for j in q)
                                   for q, m in marked.items())
        values.append((total/2-marked[()], correction, f))
    return values


@cache
def coefficients(upper):
    """Majorize the auxiliary count at each residual size from 2 to 24."""
    both = [[F(i+1) for i in range(25)] for _ in range(2)]
    out = {}
    for j in range(2, 25):
        for parity, row in enumerate(both):
            z = (-1)**(parity*(j-1))*upper**j
            for i in range(25):
                row[i] = (row[i] + (z*row[i-j] if i >= j else 0))/(1-z)
        out[j] = (both[0][j]+both[1][j])/2
    return out


def root(value, scale=2000):
    return F(isqrt(int(value*scale**2)), scale)


def beyond(x, upper):
    """Cauchy bound with a geometric majorant for sizes 25 and up."""
    r = root(F(3, 2)*(1-upper))
    require(0 < r < 1, r)
    factors = {j: 1-upper**j*(1+r**j) for j in range(2, 27)}
    if min(factors.values()) <= 0 or x >= r*factors[26]:
        return None
    first = (x/r)**25/((1-r)**2 * prod(factors[j] for j in range(2, 26)))
    return first/(1-x/(r*factors[26]))


def bound(a, A, b, B):
    """Test the rectangle [a,A] times [b,B], except t >= 31/32."""
    t = a*b
    if t >= F(31, 32):
        return True
    upper = min(F(97, 100), root(A*A*(B*B+(1-B)**2))+F(1, 2000))
    low = root(a*a*(2*b-1))
    x = (1-a)/a
    e = min(F(3, 10), x*upper, 1-t)
    phi = 1/(prod(1+upper**j for j in range(2, 19, 2)) *
             prod(1-t**j for j in range(3, 18, 2)))
    even = e**2/(1+t**2) + e**4/(1-e**2)
    odd = e**3/((1-e**2)*(1-upper**3))
    if max(even, odd) >= 1:
        return False
    g = 1-even/((1-even)*(1-odd))
    if g <= 0:
        return False
    base = 1 + (phi*g-1)*(1 if phi*g >= 1 else 1/(2*a-1))
    tail = beyond(x, upper)
    goal = F(1, 100)
    if tail is None or base-tail <= goal:
        return False
    c = coefficients(upper)
    margin = base-tail-sum(c[u]*x**u for u in range(9, 25))
    if margin <= goal:
        return False
    if margin-sum(c[u]*x**u for u in range(2, 9)) > goal:
        return True
    powers = [low**j for j in range(17)]
    for u in range(2, 9):
        loss = max((v-sum(m*powers[j] for j, m in sub.items()))/f
                   for v, sub, f in small(u, upper))
        margin -= max(0, loss)*x**u
    return margin > goal


def certify(a, A, b, B, depth=0):
    if bound(a, A, b, B):
        return 1, depth
    require(depth < 16, (a, A, b, B))
    if depth % 2 == 0:
        mid = (a+A)/2
        left = certify(a, mid, b, B, depth+1)
        right = certify(mid, A, b, B, depth+1)
    else:
        mid = (b+B)/2
        left = certify(a, A, b, mid, depth+1)
        right = certify(a, A, mid, B, depth+1)
    return left[0]+right[0], max(left[1], right[1])


if __name__ == "__main__":
    leaves, depth = certify(F(7, 10), F(1), F(2, 3), F(1))
    print("Certified rectangles", leaves, "maximum depth", depth)
