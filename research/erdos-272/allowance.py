"""Finite divisor inequalities in MINIMUM.md. Standard Python 3.10+."""
from functools import cache
from math import gcd, lcm


def check(condition, data):
    if not condition:
        raise ValueError(data)


def large_labels():
    """For 121 <= b < 14**4, the layer of b alone pays for all b rows."""
    end = 14**4
    phi = list(range(end))
    tau = [0] * end
    earlier = [-1] * end
    primes = 0
    for i in range(1, end):
        if i >= 2 and phi[i] == i:
            for j in range(i, end, i):
                phi[j] -= phi[j] // i
                if earlier[j] == -1:
                    earlier[j] = primes
            primes += 1
        for j in range(i, end, i):
            tau[j] += 1
    peak = 0
    for b in range(2, end):
        if b > 120:
            check(phi[b] - earlier[b] - peak >= 2 * (tau[b] - 1), b)
        peak = max(peak, tau[b] // 2)
    print(end - 121, "single-layer comparisons")


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


def prime(n):
    return len(divisors(n)) == 2


@cache
def pack(values, coprime):
    """Largest pairwise coprime subset, or largest divisibility antichain."""
    if not values:
        return 0
    a, rest = values[0], values[1:]
    if coprime:
        allowed = tuple(b for b in rest if gcd(a, b) == 1)
    else:
        allowed = tuple(b for b in rest if b % a != 0)
    return max(pack(rest, coprime), 1 + pack(allowed, coprime))


@cache
def capacity(e, d):
    q = divisors(d)[1]
    phi = sum(gcd(i, d) == 1 for i in range(1, d))
    first = sum(prime(i) for i in range(2, q))
    # Can d be the product of all the prime powers outside e?
    f = 1
    for p in divisors(d):
        if not prime(p):
            continue
        z = 1
        while e % (p * z) == 0:
            z *= p
        if d % (p * z):
            return phi - first
        f *= z
    r, v = d // f, e // f
    choices = tuple(t for t in divisors(v) if t < v and t < r)
    second = pack(choices, False)
    if e in (2, 3, 4) and divisors(e)[1] < q:
        second = 0  # The two kinds of charge compete for the same prime.
    return phi - first - second


def check_reference(e):
    p = divisors(e)[1]

    def paid(b, u):
        return e % (u * p) == 0 and b % (u * p) == 0

    def options(b):
        return tuple(u for u in divisors(b)[:-1] if not paid(b, u))

    possible = [b for b in range(2, 121)
                if (b > e and (e != 3 or b != 4)) or (e == 4 and b == 3)]
    for b in possible:
        check(capacity(e, b) >= 0, (e, b))
    usable = {b: options(b) for b in possible}
    # Remove labels whose marginal contribution is nonpositive.
    while True:
        keep = []
        for b in possible:
            hits = sum(e % u == 0 or any(gcd(b, c) == u and u in usable[c]
                                        for c in possible)
                       for u in usable[b])
            if 2 * hits > capacity(e, b):
                keep.append(b)
        if keep == possible:
            break
        possible = keep

    largest = 0
    positive = 0
    for mask in range(1 << len(possible)):
        labels = [b for i, b in enumerate(possible) if (mask >> i) & 1]
        value = -sum(capacity(e, b) for b in labels)
        for u in {v for b in labels for v in usable[b]}:
            ratios = tuple(b // u for b in labels if u in usable[b])
            value += 2 * max(0, pack(ratios, True) - int(e % u != 0))
        if value > 0:
            check(value == 1 and lcm(e, *labels) % 6 == 0, (e, labels, value))
            positive += 1
        largest = max(largest, value)
    return len(possible), positive, largest


def example():
    rows = [set((0, 6, z, *middle)) for z in (-6, 12)
            for middle in ((3,), (2, 4))]
    rows.append({0, 2, 3, 4, 6})

    def ap(s):
        a = sorted(s)
        return len({y - x for x, y in zip(a, a[1:])}) <= 1

    check(all(not ap(s) and {0, 6} <= s for s in rows), rows)
    for i, s in enumerate(rows):
        for t in rows[:i]:
            check(ap(s & t), (s, t))
    check(len(rows) == len(set.union(*rows)) - min(map(len, rows)) + 2, rows)


if __name__ == "__main__":
    example()
    large_labels()
    results = {e: check_reference(e) for e in range(2, 120)}
    print("reference, remaining labels, positive subsets, maximum")
    for e, values in results.items():
        if values[0]:
            print(e, *values)
    print(sum(1 << s for s, _, _ in results.values()), "subsets")
