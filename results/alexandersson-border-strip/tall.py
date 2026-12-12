"""Exact finite inequalities for the tall-index extension."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, prod

from check import partitions, require, strips


K = 22
A = F(51, 100)


def complete(j):
    return sum(A**r * (1-A)**(j-r) for r in range(j+1))


@cache
def removals(shape):
    """All choices of a last strip, including singletons."""
    size = len(shape)
    beads = {a + size - i - 1 for i, a in enumerate(shape)}
    choices = []
    for x in beads:
        for y in range(x):
            if y not in beads:
                new = sorted(beads - {x} | {y}, reverse=True)
                rest = tuple(row for i, b in enumerate(new)
                             if (row := b - size + i + 1))
                choices.append((x-y, rest))
    return choices


@cache
def factor(k, lower):
    if k == 1:
        return (1, 3)
    a = [comb(k, i) * 2**i for i in range(k+1)]
    a[k] += -(k % 2 == 0) if lower else 1
    return tuple(a)


def add_product(out, a, b):
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v


@cache
def fillings(shape, smallest, parity, lower):
    """Polynomial for fillings with given parity of the even-strip count."""
    if not shape:
        return (int(parity == 0),)
    out = [0] * (sum(shape)+1)
    for k, rest in removals(shape):
        if k >= smallest:
            prev = fillings(rest, k, parity ^ (k % 2 == 0), lower)
            add_product(out, prev, factor(k, lower))
    return tuple(out)


def finite():
    # The comparison polynomial is (1+2z)(1+3z)^(K-1).
    base = [0]*(K+1)
    add_product(base, (1, 2), tuple(comb(K-1, j)*3**j for j in range(K)))
    layers = Counter()
    for shape in partitions(K, K):
        d = min(3, K-max(shape[0], len(shape)))
        layers[d] += 1
        f = strips(shape, (1,)*K, True)
        out = [-a for a in fillings(shape, 1, 1, False)]
        # Positive terms need two final singletons.
        for j, first in removals(shape):
            if j == 1:
                for k, second in removals(first):
                    if k == 1:
                        add_product(out, (1, 6, 9), fillings(second, 1, 0, True))
        for i, (v, b) in enumerate(zip(out, base)):
            require(5*v >= (-900, -50, -5, 3)[d] * f * b, (shape, i))
    require(sum(layers.values()) == 1002, layers)
    print("Shapes checked by defect, 3 includes larger defects", sorted(layers.items()))
    loss = sum((F(3, 5)+h)*2*comb(K, d)*complete(K-d)
               for d, h in enumerate((180, 10, 1)))
    require(F(3, 5) - loss > F(23, 40), loss)
    print("Finite part lower multiplier", F(3, 5)-loss)


def pair_bound(k):
    """Power-sum expansion, bounding every nonconstant monomial separately."""
    from math import factorial

    shapes = list(partitions(2*k, 2*k))
    counts = [strips(shape, (k, k), False) for shape in shapes]
    bound = F(0)
    for q in shapes:
        mult = Counter(q)
        z = prod(j**m * factorial(m) for j, m in mult.items())
        c = sum(u * strips(shape, q, True) for u, shape in zip(counts, shapes))
        nonnegative = all(j % 2 or m % 2 == 0 for j, m in mult.items())
        bound += F(max(c, 0) if nonnegative else abs(c), z) * prod(
            A**j+(1-A)**j for j in q)
    return bound


def tail_cost(u, pair, v):
    total = prod((1+u[j])/(1-pair[j]) for j in u)
    signed = prod((1+(-1)**(j-1)*u[j])/(1-pair[j]) for j in u)
    small = sum(prod(u[j]**(m % 2) * pair[j]**(m//2)
                     for j, m in Counter(q).items())
                for n in range(3, K+1) for q in partitions(n, n)
                if q[-1] >= 3 and (n-len(q)) % 2)
    require(0 < v < 1 and max(pair.values()) < 1, v)
    return (total-signed)/2 - small + total*v/(1-v)


def tail():
    u = {j: complete(j-1) for j in range(3, K+1)}
    pair = {j: u[j]**2 for j in u}
    pair[3] = F(141, 500)
    pair[4] = F(3, 32)
    for j in (3, 4):
        require(pair_bound(j) <= pair[j], ("pair", j))
    v = A**K*(K+1-K*A)/(1-A)**2
    cost = tail_cost(u, pair, v)
    require(cost < F(14, 25), cost)
    require((F(23, 40)-F(14, 25))*F(2, 3) > F(1, 250), "margin")
    print("Tail upper multiplier below 14/25")


def intermediate():
    cuts = (51, 55, 60, 65, 68, 70)
    for left, right in zip(cuts, cuts[1:]):
        a, b = F(left, 100), F(right, 100)
        d = 1-a
        loss = F(0)
        for i, h in enumerate((180, 10, 1)):
            k = K-i
            row = b**k*d**i*a/(2*a-1)
            column = d**k+b*d**(k-1)
            loss += (F(3, 5)+h)*comb(K, i)*(row+column)
        u = {j: b**j+(1-b)**j for j in range(3, K+1)}
        v = b**(K+1)/(1-b)+(1-b)**(K+1)/b
        cost = tail_cost(u, {j: w*w for j, w in u.items()}, v)/(2*a-1)
        require(F(3, 5)-loss-cost > F(1, 16), (left, right, loss, cost))
        print("Input percentage interval", left, right, "margin above 1/16")


if __name__ == "__main__":
    finite()
    tail()
    intermediate()
