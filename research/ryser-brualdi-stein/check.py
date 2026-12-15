"""Small controls for the connected 2-plex transfer and local pivot obstruction."""

from collections import Counter
from itertools import permutations, product


def binary_lifts(n):
    # Every twist on the selected blocks of two consecutive cyclic diagonals.
    cells = [(i, (i + t) % n, (2 * i + t) % n) for i in range(n) for t in range(2)]
    checked = 0
    for bits in product(range(2), repeat=len(cells)):
        blocks = [
            [(2 * r + x, 2 * c + y, 2 * s + (x ^ y ^ bit))
             for x, y in product(range(2), repeat=2)]
            for (r, c, s), bit in zip(cells, bits)
        ]
        for j in range(len(blocks)):
            solutions = [()]
            for block in blocks[:j] + blocks[j + 1:]:
                solutions = [
                    partial + (cell,) for partial in solutions for cell in block
                    if all(all(a != b for a, b in zip(cell, old)) for old in partial)
                ]
            assert len(solutions) == 2 ** (n + 1)
            packed = {
                tuple((r ^ a, c ^ b, s ^ a ^ b) for r, c, s in solutions[0])
                for a, b in product(range(2), repeat=2)
            }
            assert packed <= set(solutions)
            assert len(set().union(*packed)) == 4 * (2 * n - 1)
            checked += 1
    print("binary twist/deletion cases", n, checked)


def connected_plex(cells, n):
    assert len(cells) == len(set(cells)) == 2 * n
    for indices in zip(*cells):
        assert Counter(indices) == {i: 2 for i in range(n)}
    reached = {cells[0]}
    while True:
        more = {v for v in cells if any(
            any(i == j for i, j in zip(u, v)) for u in reached
        )}
        if more == reached:
            return len(reached) == len(cells)
        reached = more


def affine_lifts(q):
    # Exact-cover search for a partition on four independently chosen blocks.
    if q == 3:
        add = lambda a, b: (a + b) % 3
        maps = [(0, 1, 2), (0, 2, 1)]
    else:
        add = lambda a, b: a ^ b
        maps = [(0,) + p for p in permutations((1, 2, 3))]
    blocks = []
    for j, (r, c) in enumerate(product(range(2), repeat=2)):
        A, B = maps[j % len(maps)], maps[(j + 1) % len(maps)]
        block = [
            (q * r + x, q * c + y,
             q * (r ^ c) + add(add(A[x], B[y]), j % q))
            for x, y in product(range(q), repeat=2)
        ]
        choices = []
        for perm in permutations(range(q)):
            cells = [block[q * x + perm[x]] for x in range(q)]
            if len({s for _, _, s in cells}) == q:
                choices.append(cells)
        blocks.append(choices)

    def pack(used):
        if len(used) == 4 * q * q:
            return True
        # Fix the next unused column in the first row of the first block.
        col = next(c for c in range(q) if all((r, y) != (0, c) for r, y, _ in used))
        available = [[t for t in block if used.isdisjoint(t)] for block in blocks]
        available[0] = [t for t in available[0] if t[0][1] == col]
        for pieces in product(*available):
            cells = sum(pieces, [])
            if connected_plex(cells, 2 * q) and pack(used.union(cells)):
                return True
        return False

    assert pack(set())
    print("connected partition on four blocks of size", q)


def binary_cycles():
    # (binary reduction polynomial as an integer, orbit of the successor map)
    data = [
        (19, [0, 8, 2, 15, 4, 5, 14, 7, 9, 6, 12, 11, 13, 3, 10, 1]),
        (37, [0, 25, 4, 6, 24, 2, 31, 8, 15, 23, 22, 3, 30, 16, 9, 11, 1, 20, 29, 12,
              21, 10, 5, 28, 13, 19, 18, 17, 14, 27, 26, 7]),
        (67, [0, 19, 34, 59, 12, 8, 29, 55, 17, 45, 16, 11, 44, 4, 43, 5, 6, 52, 50, 53,
              60, 3, 54, 25, 13, 56, 41, 22, 28, 33, 2, 51, 57, 38, 37, 30, 49, 48, 62,
              32, 40, 27, 23, 47, 20, 10, 21, 18, 61, 46, 9, 63, 26, 35, 36, 7, 31, 15,
              58, 39, 14, 1, 42, 24]),
        (131, [0, 111, 110, 37, 34, 115, 8, 78, 81, 49, 74, 15, 67, 55, 1, 28, 102, 68,
              17, 98, 97, 21, 65, 120, 86, 14, 7, 121, 40, 41, 116, 95, 123, 92, 32, 52,
              27, 71, 22, 61, 75, 9, 82, 118, 29, 113, 122, 105, 64, 99, 79, 63, 103,
              127, 66, 45, 117, 62, 124, 57, 25, 73, 54, 33, 89, 125, 83, 19, 6, 85, 90,
              47, 30, 16, 114, 69, 126, 36, 58, 20, 76, 100, 31, 5, 3, 119, 51, 23, 53,
              60, 108, 39, 12, 109, 38, 43, 72, 87, 48, 44, 56, 93, 70, 91, 106, 84, 24,
              26, 42, 104, 4, 107, 18, 101, 13, 10, 112, 88, 35, 2, 77, 59, 50, 96, 46,
              80, 11, 94]),
    ]
    for d, (poly, orbit) in enumerate(data, 4):
        q = 1 << d
        space = set(range(q))
        assert q <= poly < 2*q

        def linear(x):
            return (x << 1) ^ (poly if x >= q//2 else 0)

        assert len(orbit) == q and set(orbit) == space
        assert {linear(x) for x in space} == space
        assert {x ^ linear(x) for x in space} == space
        assert {x ^ linear(y) for x, y in zip(orbit, orbit[1:] + orbit[:1])} == space
        print("binary cycle and both sum permutations", q)


def matrix_products():
    # Images of the three basis vectors of F_2^3 determine the map.
    group = set()
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b != c:
            group.add((0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ a ^ b))
    allowed = {g for g in group if all(g[x] != x for x in range(1, 8))}
    assert (len(group), len(allowed)) == (168, 48)
    square = {tuple(g[i] for i in h) for g in allowed for h in allowed}
    assert len(square) > len(group) // 2
    print("binary dimension three, square of allowed set", len(square))


def periodic_example():
    # Active part of Figure 2 of Best, Pula and Wanless (arXiv:1911.05936).
    array = ["......", ".0..12", "2.13..", "32.10.", ".30.2.", "1..0.3"]
    start = [(1, 1), (2, 2), (4, 4), (5, 5)]
    matching = start.copy()
    r, a, b = 3, 3, 0
    pairs = set()
    for i in range(16):
        assert i == 0 or (r, a, b, matching) != (3, 3, 0, start)
        s = int(array[r][a])
        pairs.add((s, b))
        old_r, old_c = matching[s]
        assert int(array[old_r][old_c]) == s
        matching[s] = (r, a)
        r, a, b = old_r, b, old_c
    assert (r, a, b, matching) == (3, 3, 0, start)
    seen = {next(iter(pairs))}
    while True:
        more = {(s, c) for s, c in pairs if any(s == u or c == v for u, v in seen)}
        if more == seen:
            break
        seen = more
    assert seen == pairs and len(pairs) == 16
    print("period 16, one bipartite component, six columns and four symbols")


if __name__ == "__main__":
    binary_lifts(2)
    binary_lifts(3)
    affine_lifts(3)
    affine_lifts(4)
    matrix_products()
    binary_cycles()
    periodic_example()
