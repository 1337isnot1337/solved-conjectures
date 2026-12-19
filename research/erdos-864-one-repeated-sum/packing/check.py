"""Exact integer tests for the carry and difference-defect estimates."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def sidon(b):
    return len({x + y for x, y in combinations_with_replacement(b, 2)}) == (
        len(b) * (len(b) + 1) // 2
    )


def initial_discrepancy(b, m):
    # m times the supremum, checking both sides of every jump.
    return max(abs(m * j - len(b) * x) for i, x in enumerate(b) for j in (i, i + 1))


def verify(b, m):
    k = len(b)
    h = initial_discrepancy(b, m)
    d = Counter((x - y) % m for x in b for y in b if x != y)
    p = Counter((x + y) % m for x in b for y in b)
    a = [k - 1] + [abs(d[i] - 1) for i in range(1, m)]
    e = [max(p[i] - 2, 0) for i in range(m)]
    w = sum(v == 2 for v in d.values())
    wrap = sum(x + y - z - u == m for x, y, z, u in product(b, repeat=4))
    assert w == wrap and max(d.values(), default=0) <= 2 and max(p.values()) <= 4
    assert sum(a) == m - k * (k - 1) + 2 * w + k - 2
    assert 2 * sum(e) <= w and sum(v * v for v in e) <= w
    d[0] = k
    triples = Counter(y + z - u for y, z, u in product(b, repeat=3))
    four = Counter(x + y + z - u for x, y, z, u in product(b, repeat=4))
    observed = 0
    for t in range(-(m // 4), m // 4 + 1):
        r = sum(a[(y - t) % m] for y in b)
        q = sum(e[(t + u) % m] for u in b)
        # Direct row bound with the sawtooth and the negative-coordinate penalty.
        # All three expressions use 4m as a denominator.
        lower = sum(
            d[(y - t) % m] * (6 * m + 4 * t - 8 * y - 8 * m * (y < t))
            for y in b
        ) - sum(max(2 * m - 4 * u, 0) * p[(t + u) % m] for u in b)
        rhs = k * (m - 4 * abs(t)) - 20 * h - 6 * m * r - 2 * m * q
        assert 4 * m * triples[t] >= lower >= rhs
        observed += 1
    for s in range(-(m // 4), 2 * (m - 1) + m // 4 + 1):
        r = sum(a[(x + y - s) % m] for x in b for y in b)
        q = sum(e[(s - x + u) % m] for x in b for u in b)
        assert r <= 4 * sum(a) and q <= w + 2 * k
        tent = sum(max(m - 4 * abs(s - x), 0) for x in b)
        rhs = k * tent - 20 * k * h - 6 * m * r - 2 * m * q
        assert 4 * m * four[s] >= rhs
    return w > 0, observed


def check():
    small = Counter()
    for m in range(1, 15):
        for k in range(1, m + 1):
            if k * (k - 1) > 2 * (m - 1):
                break
            for b in combinations(range(m), k):
                if not sidon(b):
                    continue
                wrapped, observed = verify(b, m)
                small.update(sets=1, wrapped=wrapped, rows=observed)
    print("Integer Sidon sets through modulus 14:", dict(small))

    # An independent check of the useful range on lifted modular Sidon sets.
    for prime, g in [(257, 3), (401, 3), (547, 2)]:
        m = prime * (prime - 1)
        b = sorted((prime * i - (prime - 1) * pow(g, i, prime)) % m for i in range(prime - 1))
        k = len(b)
        d = Counter((x - y) % m for x in b for y in b if x != y)
        assert len(d) == k * (k - 1)
        h = initial_discrepancy(b, m)
        pairs = Counter(x + y for x in b for y in b)
        sums = Counter((x + y) % m for x in b for y in b)
        assert max(sums.values()) <= 2
        nonvacuous = 0
        for t in range(-(m // 4), m // 4 + 1, 41):
            r = sum((y - t) % m not in d for y in b) + (k - 2) * (t % m in b)
            count = sum(pairs[t + u] for u in b)
            rhs = k * (m - 4 * abs(t)) - 20 * h - 6 * m * r
            assert 4 * m * count >= rhs
            nonvacuous += rhs > 0
        print(f"Ruzsa p={prime}, sampled rows with positive lower bound: {nonvacuous}")
        assert nonvacuous


if __name__ == "__main__":
    check()
