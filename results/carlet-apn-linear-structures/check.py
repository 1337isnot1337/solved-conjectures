"""Exact finite checks for Carlet's differential-support question. No dependencies."""

from functools import reduce
from itertools import combinations, product
from operator import xor


def total(items):
    return reduce(xor, items, 0)


def walsh(values):
    data = list(values)
    step = 1
    while step < len(data):
        for start in range(0, len(data), 2 * step):
            for i in range(start, start + step):
                a, b = data[i], data[i + step]
                data[i], data[i + step] = a + b, a - b
        step *= 2
    return data


def span(masks):
    points = {0}
    for v in masks:
        points |= {x ^ v for x in points}
    return points


def cube(n, polynomial):
    """Use the cubic map after checking a full primitive cycle."""
    N = 1 << n
    powers, v = [], 1
    for _ in range(N - 1):
        powers.append(v)
        v <<= 1
        if v & N:
            v ^= polynomial
    assert v == 1 and set(powers) == set(range(1, N))
    table = [0] * N
    for i, a in enumerate(powers):
        table[a] = powers[(3 * i) % (N - 1)]
    return table


def check_graph(n, table, extra_bit=False):
    """Pack the input in the low n bits. Return None on non-Sidon graphs."""
    N = 1 << n
    size = N * N << int(extra_bit)
    assert len(table) == N and all(0 <= f < size // N for f in table)
    graph = {x | (f << n) for x, f in enumerate(table)}
    edges = {a ^ b: (a, b) for a, b in combinations(graph, 2)}
    if len(edges) != N * (N - 1) // 2:
        return None
    D = set(edges)
    s = total(graph)
    if n >= 2:
        assert s not in D
    for a in range(1, N):
        row = {a | ((v ^ table[x ^ a]) << n) for x, v in enumerate(table)}
        assert len(row) == N // 2 and row <= D and total(row) == s

    W = walsh(int(x in graph) for x in range(size))
    Y = [w * w - N for w in W]
    assert Y == [2 * h for h in walsh(int(x in D) for x in range(size))]
    sq = walsh(y * y for y in Y)
    if extra_bit:
        assert n == 4 and s
        for z, y in enumerate(Y):
            odd = (z & s).bit_count() % 2
            assert W[z] % 4 == 2 * odd
            assert y * y - 8 * y >= 16 * (N - 1) * odd

    bent = set()
    if not extra_bit:
        for v in range(1, N):
            if not any(Y[v * N:(v + 1) * N]):
                bent.add(v)
        if n >= 4 and n % 2 == 0:
            nonbent = set(range(1, N)) - bent
            base = min(nonbent)
            assert len(span(v ^ base for v in nonbent)) == N
            assert len(bent) <= N - (1 << (n // 2)) - n // 2

    periods = set()
    least = size
    for t in range(1, size):
        missing = {z for z in D if z ^ t not in D}
        dist = 2 * len(missing)
        assert dist < size
        assert 2 * size * dist == sq[0] - sq[t]
        if not dist:
            periods.add(t)
        if not extra_bit and n >= 3:
            assert dist >= 4 * N
            if n % 2 == 0 and not s and t % N == 0:
                assert dist >= 6 * N
        least = min(least, dist)
        if n <= 4:
            # Test (1), (2) and (3) against the actual uncovered edges.
            at = {x: [] for x in graph}
            for z in missing:
                for x in edges[z]:
                    at[x].append(z)
            assert sum(map(len, at.values())) == dist
            for x, inc in at.items():
                if x in edges.get(t, ()):
                    assert inc == [t]
                    continue
                cut = int(t in D)
                u, rem = divmod(N - 1 - 2 * cut - len(inc), 3)
                assert u >= 0 and rem == 0
                assert total(inc) == s ^ (t if (u + cut) % 2 else 0)
            if extra_bit and t % N == 0:
                for h in range(1, N):
                    singles = [z for z in missing if z % N == h]
                    assert len(singles) >= 2 and len(singles) % 2 == 0
                    if len(singles) == 2:
                        assert total(singles) == s ^ t
                        assert all(len(at[x]) >= 6 for z in singles for x in edges[z])
                assert 3 * dist >= 14 * N - 8
    assert periods == ({s} if n == 2 else set())
    return least, len(bent)


def small():
    for n, count in [(1, 1), (2, 3), (3, 168)]:
        # Subtracting an affine map uniquely makes the values at 0 and
        # the basis zero. This shears the pair sums and preserves bentness.
        N = 1 << n
        free = [x for x in range(N) if x.bit_count() > 1]
        passed = 0
        for values in product(range(N), repeat=len(free)):
            table = [0] * N
            for x, y in zip(free, values):
                table[x] = y
            pair = check_graph(n, table)
            if pair is not None:
                passed += 1
                if n == 3:
                    assert pair == (32, 0)
        assert passed == count
        print(f"n={n}: {passed} APN among {N**len(free)} normalized maps")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    small()
    for n, poly in [(3, 0b1011), (4, 0b10011), (5, 0b100101), (6, 0b1000011)]:
        result = check_graph(n, cube(n, poly))
        assert result is not None
        if n == 3:
            assert result == (32, 0)
        if n == 4:
            assert result[1] == 10
        print(f"n={n}: cube map, minimum change {result[0]}, bent masks {result[1]}")

    # A Sidon set in nine dimensions obtained by adding an output bit to
    # a four-bit graph. Exercises nonzero-sum identities without presuming
    # existence of a full-degree APN map from n bits to n bits.
    table = cube(4, 0b10011)
    table[0] ^= 16
    assert check_graph(4, table, extra_bit=True) is not None
    print("Additional nonzero-sum Sidon set in nine dimensions passed.")


if __name__ == "__main__":
    main()
