"""Small exact checks for the polynomial-layer and transversal stability proofs."""

from collections import Counter
from itertools import combinations, product


def one_line(n):
    """Enumerate all pair-disjoint families of subsets of size at least three."""
    subsets = []
    for size in range(3, n + 1):
        for block in combinations(range(n), size):
            mask = sum(1 << (i * n + j) for i, j in combinations(block, 2))
            subsets.append((mask, size))

    def visit(start, used, largest, count):
        missing = n * (n - 1) - 2 * used.bit_count()
        assert 4 * missing >= n * (n - largest) - 16 * n * count
        # Adding an unused two-point block reduces the left side by 8
        # and the right side by at least 16*n. Ignore empty and singleton sets.
        total = 1
        for j in range(start, len(subsets)):
            pairs, size = subsets[j]
            if not (pairs & used):
                total += visit(j + 1, used | pairs, size, count + 1)
        return total

    return visit(0, 0, 0, 0)


def check_pairs(blocks, m, q):
    seen = set()
    for block in blocks:
        assert len(block) >= 2
        assert len({x for x, _ in block}) == len(block)
        assert all(0 <= x < m and 0 <= b < q for x, b in block)
        for pair in combinations(sorted(block), 2):
            assert pair not in seen
            seen.add(pair)
    assert len(seen) == m * (m - 1) * q * q // 2


def tangent(p):
    """Compute tangent parameters and intercepts at both images independently."""
    count = 0
    for poly in ((0,), (2, 1, 1), (1, 2, 0, 3), (3, 1, 4, 1, 2)):
        def f(x):
            return sum(a * x**i for i, a in enumerate(poly)) % p

        def df(x):
            return sum(i * a * x**(i - 1) for i, a in enumerate(poly) if i) % p

        def curve(x, b, r):
            t = (r - df(x)) % p
            return t, (b - f(x) - t * x) % p

        for x, b, r, d in product(range(p), repeat=4):
            y, c = (x + d) % p, (b + r * d) % p
            h = sum(a * y**j * x**(i - 1 - j)
                    for i, a in enumerate(poly) for j in range(i)) % p
            left = curve(x, b, r + df(x) - h)
            right = curve(y, c, r + df(y) - h)
            assert left == right
            if not d:
                assert h == df(x) and left == curve(x, b, r)
            count += 1
    return count


def split_lines(p):
    """All y=b lines lose (0,b). Put the missing pairs in the quadratic layer."""
    lines = [{(x, (t * x + z) % p) for x in range(p)}
             for t, z in product(range(p), repeat=2)]
    fragments = [line - {(0, z)} if t == 0 else line
                 for (t, z), line in zip(product(range(p), repeat=2), lines)]
    others = []
    for z, s in product(range(p), range(1, p)):
        curve = {(x, (x * x - s * x + z) % p) for x in range(p)}
        pair = {(0, z), (s, z)}
        assert pair <= curve
        assert max(len(line & curve) for line in lines) == 2
        others.append(pair)

    check_pairs(fragments + others, p, p)
    assert sum(len(line) == p for line in fragments) == p * p - p
    assert len(fragments) + len(others) == 2 * p * p - p
    d = Counter(point for line, block in zip(lines, fragments) for point in line - block)
    for block in others:
        assert len(block) * (len(block) - 1) <= 2 * sum(d[v] for v in block)
    return len(others)


def mixed_binary(q, modulus):
    """Use two layers selected by the cosets of an additive hyperplane."""
    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= modulus
        return c

    m = q // 2
    universe = set(range(q))
    assert all({mul(a, b) for b in universe} == universe for a in range(1, q))
    for x, y in combinations(range(m), 2):
        assert {t ^ (0 if t < m else x ^ y) for t in universe} == universe
    blocks = []
    for t, z in product(range(q), repeat=2):
        blocks.append({(x, z ^ mul(t, x) ^ (0 if t < m else mul(x, x)))
                       for x in range(m)})
    check_pairs(blocks, m, q)
    return len(blocks)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    print("Single-line families", {s: one_line(s) for s in (4, 5, 6)})
    print("Tangent identities", sum(tangent(p) for p in (2, 3, 5, 7, 11)))
    print("Reassigned pairs", {p: split_lines(p) for p in (5, 7, 11, 13)})
    print("Mixed binary blocks", {q: mixed_binary(q, f)
                                   for q, f in ((8, 0b1011), (16, 0b10011),
                                                (32, 0b100101))})


if __name__ == "__main__":
    main()
