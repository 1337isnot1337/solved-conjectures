"""Finite checks for gaps and intervals of prime cyclic basis orders."""

from itertools import product
from math import isqrt


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def diameter(p, *other):
    # Breadth first search with the indicated steps.
    steps = (1, *other)
    queue = [0]
    dist = [-1]*p
    dist[0] = 0
    for x in queue:
        for a in steps:
            y = (x+a) % p
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                queue.append(y)
    assert len(queue) == p
    return dist[queue[-1]]


def norm(n):
    # Test directly using 4n = (2x-y)^2 + 3y^2.
    if n < 0:
        return False
    for y in range(isqrt(4*n//3) + 1):
        a = 4*n - 3*y*y
        r = isqrt(a)
        if r*r == a and (r+y) % 2 == 0:
            return True
    return False


def necessary(p, d):
    n = d+2
    return any(norm(n*n-n*c+c*c-3*p) for c in range(n))


def spectrum(p):
    # Every three-set is affinely equivalent to {0,1,r}.
    orders = {diameter(p, r) for r in range(2, p)}
    assert all((d+2)**2 >= 3*p and necessary(p, d) for d in orders)
    return orders


def check_diagrams():
    counts = [0, 0]
    for left in range(3, 14):
        for v in range(1, 14):
            n = left+v
            for u in range(1, left):
                for y in range(1, left-u):
                    if u+y <= left-v:
                        continue
                    p = left*v + u*y
                    if not prime(p):
                        continue
                    assert n*n - 4*p == (v-left)**2 - 4*u*y
                    r = left*pow(y, -1, p) % p
                    assert 1 < r < p and diameter(p, r) == n-2
                    counts[int(n*n > 4*p)] += 1
    print("Diagrams with negative and positive discriminant", *counts)


def check_radices():
    for k, limit in [(3, 7), (4, 6)]:
        count = 0
        for bases in product(range(2, limit), repeat=k):
            weights = [1]
            for radix in bases[:-1]:
                weights.append(weights[-1]*radix)
            total = weights[-1]*bases[-1]
            for p in range(total-weights[-1]+1, total):
                if not prime(p):
                    continue
                residue = total-p
                cost = 0
                for radix in bases[:-1]:
                    residue, digit = divmod(residue, radix)
                    cost += digit
                if cost <= bases[-1]:
                    assert diameter(p, *weights[1:]) == sum(bases)-k-1
                    count += 1
        print("Radix lists and primes", k, count)


def examples():
    # First examples and a pair of longer obstructions.
    for a, b, gap in [(6, 1, 1), (14, 1, 1), (67, 2, 2), (598, 1, 3)]:
        p = 3*a*a - b*b
        assert prime(p) and 3*b*b < 6*a-1
        d = 3*a-2
        r = (2*a+b)*pow(a, -1, p) % p
        assert 1 < r < p and diameter(p, r) == d
        for s in range(1, gap+1):
            assert not necessary(p, d+s)
        if p <= 600:
            orders = spectrum(p)
            assert min(orders) == d
            assert all(d+s not in orders for s in range(1, gap+1))
            print("Smallest two orders", p, sorted(orders)[:2])
        print("Prime, second step, minimum, excluded shifts", p, r, d, gap)


if __name__ == "__main__":
    count = 0
    for p in range(3, 100):
        if prime(p):
            spectrum(p)
            count += p-2
    print("Normalized bases checked below 100", count)
    examples()
    check_diagrams()
    check_radices()
