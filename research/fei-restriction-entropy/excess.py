"""Numerical checks for the selected positive-part bound, using the standard library."""

from itertools import product
from math import log, log1p, sqrt
from random import Random

from check import entropy_term as h, walsh
from selection import upper

ALPHA = 7 / 3


def price(t):
    return -ALPHA * t * log1p(-2 / (ALPHA * t))


def value(a, q):
    return sum(h(x) - ALPHA * s.bit_count() * x * log(x / a[s] ** 2)
               for s, x in enumerate(q) if x)


def drift(a, q):
    n = len(a).bit_length() - 1
    loss = (n - 1) * value(a, q)
    for i in range(n):
        bit = 1 << i
        for sign in (-1, 1):
            c, child = [], []
            for s, x in enumerate(a):
                if s & bit:
                    continue
                y = a[s + bit]
                c.append(x + sign * y)
                density = (q[s] + q[s + bit]) / (x*x + y*y) if s and (x or y) else 0
                upper(density, 1)
                child.append(density * c[-1] ** 2)
            loss -= value(c, child) / 2
    tau = sum(x*x for s, x in enumerate(a) if s.bit_count() >= 2)
    budget = sum(s.bit_count() * price(s.bit_count() - 1) * q[s]
                 for s in range(len(a)) if s.bit_count() >= 2)
    upper(loss, budget + (10 / 3) * tau)


def test(f, deep, rng):
    a = [x / len(f) for x in walsh(f)]
    q = [0.0] * len(f)
    excess = deficit = 0.0
    singles = []
    tau = 0.0
    for s, x in enumerate(a):
        if not s or not x:
            continue
        k, weight = s.bit_count(), x * x
        if k == 1:
            singles.append(weight)
        else:
            tau += weight
        deficit += weight * (k - 1)
        term = -log(weight) - 2 * k * log(k)
        if k == 1 or term > 0:
            q[s] = weight
            excess += weight * term
    upper(excess, 10 * deficit)
    upper(2 * (sum(singles)**2 - sum(x*x for x in singles)), (1 + sqrt(5))**2 * tau)
    if deep:
        drift(a, q)
        drift(a, [rng.random() * x*x if s else 0 for s, x in enumerate(a)])


def main():
    total = 0
    for k in range(2, 10001):
        total += price(k - 1) / (k - 1)
        upper(k * (total - 2 * log(k)), (20 / 3) * (k - 1))
    rng = Random(8108522832)
    count = deep = 0
    for n in range(1, 10):
        if n <= 4:
            tests = product((-1, 1), repeat=1 << n)
        else:
            tests = ([rng.choice((-1, 1)) for _ in range(1 << n)] for _ in range(25))
        for f in tests:
            full = n != 4 or count % 127 == 0
            test(f, full, rng)
            count += 1
            deep += int(full)
    print(f"{count} functions, {2 * deep} drift tests, price bound through 10000")


if __name__ == "__main__":
    main()
