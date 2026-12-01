"""Check the three Pell indices and ramified valuations using exact integers."""
from functools import cache
from math import gcd, isqrt, prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


@cache
def fundamental(d):
    """First norm-one continued-fraction convergent of sqrt(d)."""
    root = isqrt(d)
    m, denom, a = 0, 1, root
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x0, x1 = x1, a * x1 + x0
        y0, y1 = y1, a * y1 + y0
        if x1 * x1 - d * y1 * y1 == 1:
            return x1, y1
        m = denom * a - m
        denom = (d - m * m) // denom
        a = (root + m) // denom


def index(d, rational_part):
    x, y = fundamental(d)
    X, Y, k = x, y, 1
    while X < rational_part:
        X, Y = x * X + d * y * Y, x * Y + y * X
        k += 1
    assert X == rational_part
    return k, Y


def main():
    incidences = from_index = from_unit = 0
    for n in range(4, 20001, 4):
        fac = [factors(t) for t in (n - 1, n, n + 1)]
        a, b, c = [prod(p for p, e in fs.items() if e % 2) for fs in fac]
        tests = []
        indices = []
        for d, X in ((a * b, 2 * n - 1), (a * c, n), (b * c, 2 * n + 1)):
            k, Y = index(d, X)
            indices.append(k)
            _, y = fundamental(d)
            for fs in fac:
                for p, e in fs.items():
                    if p == 2 or d % p:
                        continue
                    incidences += 1
                    assert valuation(Y, p) == (e - 1) // 2
                    assert (Y % p == 0) == (k * y % p == 0)
                    if p >= 5:
                        assert valuation(Y, p) == valuation(k, p) + valuation(y, p)
                    from_index += k % p == 0
                    from_unit += y % p == 0
                    tests.append(k * y % p == 0)
        assert gcd(indices[0], indices[2]) == 1
        assert all(tests) == all(e >= 2 for fs in fac for e in fs.values())
    assert from_index and from_unit
    assert fundamental(15) == (4, 1)
    assert index(15, 244) == (3, 63)
    print(f"5000 centers, {incidences} ramified incidences, "
          f"{from_index} supplied by an index, {from_unit} by a fundamental coefficient")


if __name__ == "__main__":
    main()
