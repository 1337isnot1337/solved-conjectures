"""Check the inputs and exhaust the quintic case. Standard Python 3.10+."""

from itertools import combinations, product
from math import comb


def require(test, reason):
    if not test:
        raise ValueError(reason)


def compositions(total, width):
    if width == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, width - 1):
                yield (first,) + rest


def box(u):
    return set(product(*(range(i + 1) for i in u)))


def counts(ideal, degree):
    h = [0] * (degree + 1)
    for u in ideal:
        h[sum(u)] += 1
    return h


def differences(a):
    return [a[0]] + [y - x for x, y in zip(a, a[1:])]


def macaulay(n, degree):
    result = 0
    while n:
        low, high = degree, degree + n
        while low + 1 < high:
            mid = (low + high) // 2
            if comb(mid, degree) <= n:
                low = mid
            else:
                high = mid
        n -= comb(low, degree)
        result += comb(low + 1, degree + 1)
        degree -= 1
        require(degree > 0 or n == 0, "Macaulay expansion")
    return result


def check_family():
    p = counts(box((1,) * 5), 5)
    q = counts(box((2, 2)), 4)
    for e in range(5, 101):
        require(p == [comb(e, i) for i in range(e + 1)], (e, "P"))
        require(len(q) == e and q[-1] == 1, (e, "Q"))
        require(all(a >= b for a, b in zip(p, q)), (e, "coefficients"))
        m = (e + 1) // 2
        a, b = differences(p), differences(q)
        require(all(a[i] >= b[i] for i in range(m + 1)), (e, "differences"))
        h = [x + y for x, y in zip(p, [0] + q, strict=True)]
        require(h[1] == e + 1 and h[-2:] == [2 * e - 3, 2], (e, "ends"))
        require(sum(h) == 41 * (2 ** (e - 5)), (e, "size"))
        d = differences(h)
        first_fall = next(i for i, value in enumerate(d) if value < 0)
        require(all(value <= 0 for value in d[first_fall:]), (e, "unimodality"))
        for i in range(1, first_fall - 1):
            require(d[i + 1] <= macaulay(d[i], i), (e, "growth", i))
        p, q = ([x + y for x, y in zip(r + [0], [0] + r, strict=True)] for r in (p, q))
    print("Input inequalities, total and first-difference tests passed for e = 5 through 100.")


def check_quintics():
    target = [1, 6, 12, 13, 7, 2]
    boxes = [box(u) for u in compositions(5, 6)]
    tested = 0
    for a, b in combinations(boxes, 2):
        require(counts(a | b, 5) != target, "quintic counterexample failed")
        tested += 1
    require(len(boxes) == 252 and tested == 31626, "exhaustive enumeration")
    print("All 31,626 unordered pairs of distinct quintics in six variables excluded.")


if __name__ == "__main__":
    check_family()
    check_quintics()
