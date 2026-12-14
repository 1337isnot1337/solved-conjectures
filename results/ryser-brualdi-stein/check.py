"""Small controls for the connected 2-plex transfer."""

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


if __name__ == "__main__":
    binary_lifts(2)
    binary_lifts(3)
    affine_lifts(3)
    affine_lifts(4)
    matrix_products()
