"""Finite controls for EG16-DYADIC-ENTROPY.md. Standard Python only."""

from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

# Label the four vertices in a column 0,1,2,3 from top to bottom.
ACROSS = ((0, 0), (2, 1), (3, 3))
PAIRS = tuple(combinations(range(3), 2))


def dyadic(n):
    return n >= 4 and n & (n - 1) == 0


def positions(r):
    m = 1 << r
    base = 16 * m
    return [sum(3 * ((i >> (r * h)) % m) * base ** (h + 1) for h in range(r))
            for i in range(m**r)]


def enumerate_cycles(horizontal, vertical):
    """Direct search in the weighted skeleton. All suppressed interiors are private."""
    graph = [[] for _ in range(4 * len(vertical))]

    def add(i, j, w):
        graph[i].append((j, w))
        graph[j].append((i, w))

    for i, weights in enumerate(vertical):
        for h, w in enumerate(weights):
            add(4 * i + h, 4 * i + h + 1, w)
    for i, weights in enumerate(horizontal):
        for (u, v), w in zip(ACROSS, weights):
            add(4 * i + u, 4 * i + 4 + v, w)

    count = Counter()
    for start in range(len(graph)):
        stack = [(start, 1 << start, 0)]
        while stack:
            u, mask, length = stack.pop()
            for v, w in graph[u]:
                if v == start and mask.bit_count() >= 3:
                    count[length + w] += 1
                if v > start and not mask & (1 << v):
                    stack.append((v, mask | (1 << v), length + w))
    assert all(n % 2 == 0 for n in count.values())
    return Counter({length: n // 2 for length, n in count.items()})


def transfer(points):
    """Count connected cycles by the live pair and the number of vertical edges."""
    count = Counter()
    for i in range(len(points) - 1):
        states = Counter({((p, q), ACROSS[q][0] - ACROSS[p][0]): 1 for p, q in PAIRS})
        for j in range(i + 1, len(points)):
            after = Counter()
            for ((p, q), v), n in states.items():
                left = [ACROSS[p][1], ACROSS[q][1]]
                count[points[j] - points[i] + v + left[1] - left[0]] += n
                for pair in PAIRS:
                    right = [ACROSS[x][0] for x in pair]
                    # The two ordered connections must not overlap. This excludes
                    # the pairing that closes a left component and starts a new one.
                    if max(left[0], right[0]) >= min(left[1], right[1]):
                        continue
                    step = sum(abs(x - y) for x, y in zip(left, right))
                    after[pair, v + step] += n
            states = after
    return count


def main():
    p = positions(2)
    cycles = transfer(p)
    assert not any(map(dyadic, cycles))
    rail = [((y - x) // 2,) * 3 for x, y in zip(p, p[1:])]
    for size in range(2, 10):
        assert enumerate_cycles(rail[:size-1], [(1, 1, 1)] * size) == transfer(p[:size])
    print("r=2 transfer", cycles.total(), "cycles,", len(cycles), "lengths")

    # Check every possible bounding interval of columns, including nonrealized shifts.
    p = positions(3)
    for i, j in combinations(range(len(p)), 2):
        d = p[j] - p[i]
        assert not dyadic(d) and d + 3 * (j - i + 1) < 1 << d.bit_length()
    print("r=3", len(p) * (len(p) - 1) // 2, "column pairs")

    rng = Random(29616)
    for _ in range(80):
        h = [tuple(rng.randint(1, 9) for _ in range(3)) for _ in range(4)]
        v = [[rng.randint(1, 9) for _ in range(3)] for _ in range(5)]
        v[2][2] = 1
        lengths = enumerate_cycles(h, v)
        direct = sum(x[0] + x[1] for x in h) + sum(x[1] for x in v[:4])
        direct += v[0][0] + v[4][0]
        gains = [v[i][2] + v[j][2] + sum(h[k][2] - h[k][1] - v[k+1][1]
                                        for k in range(i, j))
                 for i, j in combinations((1, 2, 3), 2)]
        assert gcd(*gains) in (1, 2)
        assert all(direct + gain in lengths for gain in [0] + gains)
    print("80 weighted strips checked by direct cycle search")


if __name__ == "__main__":
    main()
