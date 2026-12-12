"""Exact finite checks for HOLES.md, standard Python 3.10+."""

from fractions import Fraction
from math import gcd


def totients(limit):
    phi = list(range(limit))
    for p in range(2, limit):
        if phi[p] == p:
            for x in range(p, limit, p):
                phi[x] -= phi[x] // p
    return phi


def records(phi, a, b):
    """Record values of b A(t,t) - a P(t,t) with primitive bad pairs."""
    result = {}
    total = best = 0
    for t in range(2, len(phi)):
        total += phi[t]
        value = b * (t * t + 2 * t - 5) - a * (4 * total - 2)
        if value > best:
            result[t] = best = value
    return result


def cost(jumps, a, b):
    last = 0
    answer = Fraction(3 * (b - a), 4 * b)
    for t, value in jumps.items():
        answer += Fraction(value - last, 2 * t * b)
        last = value
    return answer


def direct(phi):
    # Cross-check both the diagonal formula and the reduction to squares
    # against the literal definitions on small rectangles including the axes.
    size = 24
    for a, b in [(20, 23), (33, 40)]:
        table = {}
        for i in range(size + 1):
            for j in range(size + 1):
                count = sum(x + y >= 3 for x in range(i + 1) for y in range(j + 1))
                points = [x for x in range(-i, j + 1) if x]
                pairs = 0
                for x in points:
                    for y in points:
                        if x >= y or gcd(x, y) != 1:
                            continue
                        l, m, r = sorted((0, x, y))
                        pairs += l + r != 2 * m
                table[i, j] = b * count - a * pairs
        for (i, j), z in table.items():
            assert 2 * z <= table[i, i] + table[j, j]
            if i == j:
                if i < 2:
                    assert z == 0
                else:
                    assert z == b * (i * i + 2 * i - 5) - a * (4 * sum(phi[2:i+1]) - 2)


def main():
    phi = totients(30_000)
    direct(phi)
    first = records(phi, 20, 23)
    assert first == {2: 29, 3: 30, 4: 77, 6: 149, 10: 205, 16: 229}
    assert cost(first, 20, 23) == Fraction(3011, 2760)
    second = records(phi, 33, 40)
    c = cost(second, 33, 40)
    assert c == Fraction(1010930972463, 288843016000) < Fraction(7, 2)
    print("20/23", first, "cost", cost(first, 20, 23))
    print("33/40", len(second), "records, last at", max(second), "cost", c)


if __name__ == "__main__":
    main()
