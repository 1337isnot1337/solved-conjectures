"""Finite checks for the ordering lemma. Run with Python 3, no dependencies."""

from collections import Counter
from random import Random


def ordered(W, r, unit, sigma):
    """All weights and sigma are scaled by unit, with total (r-1)*unit."""
    left = [1 << i for i in range(r)]
    prefixes = [0]
    order = []

    def inc(x, mask):
        return W[x | mask] - W[mask]

    def take(x):
        left.remove(x)
        order.append(x)
        prefixes.append(prefixes[-1] | x)

    if max(W[x] for x in left) >= unit - sigma:
        while left:
            take(max(left, key=lambda x: inc(x, prefixes[-1])))
        return order, "greedy"

    end = [x for x in left if W[(len(W) - 1) ^ x] < unit]
    if r == 2 or len(end) >= 2:
        return [x for x in left if x not in end] + end, "terminal"

    case = "none"
    if not end:
        take(next(x for x in left
                  if sum(inc(y, x) <= unit for y in left if y != x) >= 2))
    else:
        x, = end
        z = min((y for y in left if y != x), key=lambda y: inc(y, x))
        if all(inc(y, x) <= unit for y in left if y != x):
            take(x)
            case = "first"
        else:
            take(z)
            take(x)
            case = "second"

    while left:
        def score(x):
            return max(0, *(inc(x, s) - j * unit
                            for j, s in enumerate(prefixes) if j))

        take(max(left, key=score))
    return order, case


def check(F, count):
    r = len(F).bit_length() - 1
    unit = F[-1] * r
    W = [x * r * (r - 1) for x in F]
    threshold = unit - max(W[1 << i] for i in range(r))
    for sigma in sorted({0, unit // r, unit, max(0, threshold), max(0, threshold - 1)}):
        order, case = ordered(W, r, unit, sigma)
        count[case] += 1
        assert sorted(order) == [1 << i for i in range(r)]
        u = [min(unit // r, sigma)] + [unit] * (r - 2) + [sigma]
        prefix = 0
        for i, x in enumerate(order):
            for j in range(i, r):
                lhs = W[prefix | order[j]] - W[prefix] + sum(u[i:j+1])
                assert lhs <= W[-1] + sigma, (F, sigma, order, i, j)
            prefix |= x


def enumerate_functions(r, cap, count):
    """All monotone supermodular integer tables with F(empty)=0 and F(V)=cap."""
    F = [0] * (1 << r)
    F[-1] = cap

    def visit(s):
        bits = [1 << i for i in range(r) if s >> i & 1]
        lo = max(F[s ^ x] for x in bits)
        for i, x in enumerate(bits):
            for y in bits[:i]:
                lo = max(lo, F[s ^ x] + F[s ^ y] - F[s ^ x ^ y])
        if s == len(F) - 1:
            if lo <= cap:
                check(F, count)
            return
        for F[s] in range(lo, cap + 1):
            visit(s + 1)

    visit(1)


def main():
    count = Counter()
    for r, cap in [(2, 12), (3, 9), (4, 3)]:
        enumerate_functions(r, cap, count)
    print("Exhaustive integer tables, orders checked", dict(count))

    # Positive mixtures of convex functions of intersection sizes.
    rng = Random(1731)
    for r in range(3, 11):
        for _ in range(80):
            F = [0] * (1 << r)
            for _ in range(rng.randrange(1, 2*r)):
                t = rng.randrange(1, 1 << r)
                k = rng.randrange(t.bit_count())
                c = rng.randrange(1, 11)
                for s in range(len(F)):
                    F[s] += c * max(0, (s & t).bit_count() - k)
            check(F, count)
    assert set(count) == {"greedy", "none", "terminal", "first", "second"}
    print("Including mixtures, orders checked", dict(count))


if __name__ == "__main__":
    main()
