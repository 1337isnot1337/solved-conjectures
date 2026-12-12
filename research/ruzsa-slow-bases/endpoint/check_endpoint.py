"""Finite arithmetic tests for the endpoint reduction. Uses Python's integer arithmetic."""

from itertools import product
from math import comb


def check(flag):
    if not flag:
        raise ArithmeticError("endpoint check failed")


def ramps(prime, length, level, x):
    # All f_k and b_k are multiplied by prime, including saturated values.
    if length == 0:
        return 0, prime if level == 0 else 0
    dist = min(x + 1, length - x) if x < length else 0
    f = min(prime, max(0, (dist << level) - prime))
    if level == 0:
        return f, prime
    edge = min(x, prime - x, (x - length + 1) % prime, (length - 1 - x) % prime)
    b = min(prime, max(0, (4 * prime - (edge << (level - 1))) // 2))
    return f, b


def vectors(prime, length, limit, x):
    inside = prime if x < length else 0
    u, b = [], []
    prev = 0
    for level in range(limit + 2):
        f, bound = ramps(prime, length, level, x)
        check(0 <= inside - prev <= bound)
        value = f if level <= limit else inside
        u.append(value - prev)
        b.append(bound)
        prev = value
    check(sum(u) == inside and min(u) >= 0)
    return tuple(u), tuple(b), inside


def box_checks():
    tests = 0
    for prime, limit in ((5, 2), (11, 3), (17, 4), (1031, 4)):
        lengths = range(prime + 1) if prime < 100 else (0, 1, 7, 104, 512, 1030, 1031)
        types = {vectors(prime, k, limit, x)
                 for k in lengths for x in range(prime)}
        if prime > 100:
            # Pair the larger sample with all types from a different digit prime.
            seconds = {vectors(7, k, limit, x) for k in range(8) for x in range(7)}
        else:
            seconds = types
        for (u, b, x), (v, c, y) in product(types, seconds):
            lower = sum(u[k] * sum(v[:limit - k + 1]) for k in range(limit + 1))
            margin = sum(b[k] * c[limit + 1 - k] for k in range(limit + 2))
            check(lower <= x * y <= lower + margin)
            tests += 1
    for m in range(1, 17):
        for total in range(1, 65):
            # Coefficient majorant at 1/sqrt(2), using 1/(1-1/sqrt(2)) < 4.
            check(comb(total + m - 1, m - 1) ** 2 <= (1 << (total + 4 * m)))
    return tests


def moment_checks():
    # At theta=4 log(2), test both convexity steps as integer inequalities.
    tests = 0
    for w in range(1, 65):
        for u in range(2 * w + 1):
            check(2 * w * ((1 << (2 * u)) - 1) <= u * ((1 << (4 * w)) - 1))
            for v in range(17):
                check(2 * ((1 << (u + v)) - 1) <= (1 << (2 * u)) + (1 << (2 * v)) - 2)
                tests += 1
    return tests


def matching_checks():
    # Exact Bernoulli expectations of the sum over selected matchings.
    edges = list(combinations_of_two(5))
    tests = 0
    for mask in range(1 << len(edges)):
        present = [(e, 1 + i % 3) for i, e in enumerate(edges) if (mask >> i) & 1]
        expansion = 0
        factor = 1
        for _, weight in present:
            factor *= 4 + (1 << weight) - 1
        for pick in range(1 << len(present)):
            used = 0
            term = 1
            for i, (edge, weight) in enumerate(present):
                if not (pick >> i) & 1:
                    continue
                if used & edge:
                    term = 0
                    break
                used |= edge
                term *= (1 << weight) - 1
            expansion += term * (1 << (5 - used.bit_count()))
        check(expansion * (4 ** len(present)) <= 32 * factor)
        tests += 1
    return tests


def combinations_of_two(n):
    for j in range(n):
        for i in range(j):
            yield (1 << i) | (1 << j)


if __name__ == "__main__":
    print("box products", box_checks())
    print("convexity tests", moment_checks())
    print("matching graphs", matching_checks())
