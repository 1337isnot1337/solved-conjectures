"""Check the digit and square construction on small exact models."""

from collections import Counter
from itertools import product
from math import isqrt


def place(t, s, q):
    value = 0
    power = 1
    while t:
        t, digit = divmod(t, s)
        value += digit * power
        power *= q
    return value


def prime_after(n):
    return next(k for k in range(n + 1, 2 * n)
                if all(k % i for i in range(2, isqrt(k) + 1)))


def check(weights, s, m):
    c = sum(weights)
    q = 2 * c * (s - 1) + 1
    full = (*weights, c)

    def total(xs):
        return sum(w * x for w, x in zip(full, xs))

    # Exhaust the digit kernel, allowing every signed difference.
    for d in product(range(1 - s, s), repeat=len(full)):
        if total(d) == 0:
            assert all(v == -d[-1] for v in d[:-1])

    # A concrete thin Behrend layer given by vectors with a fixed
    # number of ones, read in base c+1. The test uses the largest
    # such layer fitting in the specified parameter interval.
    size = s**m
    groups = {}
    for t in range(size):
        j, norm = t, 0
        while j:
            j, digit = divmod(j, c + 1)
            norm += digit**2
            if digit > 1:
                break
        else:
            groups.setdefault(norm, []).append(t)
    layer = max(groups.values(), key=len)
    p = prime_after(c * size)
    encoded = {t: 1 + place(t, s, q) + q**m * (t * t % p) for t in layer}
    assert min(encoded.values()) >= 1 and max(encoded.values()) <= q**m * p
    sums = {}
    for xs in product(layer, repeat=len(full)):
        v = total([encoded[t] for t in xs])
        if v in sums:
            # Compare actual coefficient totals, independently of any
            # claimed characterization of the allowed exchanges.
            def signature(values):
                result = Counter()
                for t, w in zip(values, full):
                    result[t] += w
                return result
            assert signature(sums[v]) == signature(xs)
        else:
            sums[v] = xs
    k = len(layer)
    inputs = k**len(full)
    assert len(sums) == inputs - k * (k - 1) // 2
    print(full, "digits", s, "length", m, "size", k,
          "inputs", inputs, "distinct", len(sums))


if __name__ == "__main__":
    for args in [((1, 2), 2, 18), ((2, 3), 3, 11), ((1, 3), 2, 14),
                 ((3, 4), 4, 8), ((1, 2, 4), 2, 15),
                 ((1, 2, 4, 8), 2, 16)]:
        check(*args)
