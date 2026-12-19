"""Integer checks for Jeffries 6.27. Run with Python 3.12, assertions enabled."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod


def subsets(items, least=0, most=None):
    for s in range(least, (len(items) if most is None else most) + 1):
        yield from combinations(items, s)


def multiply(a, b):
    """GF(8) in the basis 1, x, x^2 modulo x^3 + x + 1."""
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return v


def cubic_table():
    values = {}
    for c2, c1, c0 in product(range(8), repeat=3):
        def f(x):
            return multiply(multiply(x ^ c2, x) ^ c1, x) ^ c0

        b = f(4) + 8 * f(5) + 64 * f(6)
        assert b not in values
        values[b] = (tuple(map(f, range(4))), f(4))
    assert len(values) == 512
    return values


def check_full_construction():
    """Walk every layer, accumulating moments by its actual permutation."""
    games = {
        (0, 1): (2, 1), (0, 2): (1, 1), (0, 3): (1, 2),
        (1, 2): (2, 1), (1, 3): (1, 1), (2, 3): (2, 1),
        (0, 1, 2): (1, 3, 2), (0, 1, 3): (2, 2, 1),
        (0, 2, 3): (3, 1, 1), (1, 2, 3): (1, 1, 1),
    }
    assert set(games) == set(subsets(range(4), 2, 3))
    table = cubic_table()
    slots = list(permutations(range(3)))
    pairs = list(combinations(range(3), 2))
    depth = 512 * 36
    faces = 4 * 6 * 3 * depth
    orders = {}
    changes = {}
    for b, (values, aux) in table.items():
        fibers = [[i for i, v in enumerate(values) if v == y] for y in range(8)]
        S = tuple(fibers[0])
        for p, (a, z) in enumerate(pairs):
            for negative in (False, True):
                groups = [group.copy() for group in fibers]
                if negative and z < len(S):
                    groups[0][a], groups[0][z] = groups[0][z], groups[0][a]
                for t, order in enumerate(slots):
                    orders[b, p, negative, t] = tuple(
                        group[j] for group in groups for j in order if j < len(group)
                    )
            if z >= len(S) or (len(S) == 2 and aux != 0):
                continue
            ranks = games[S]
            if ranks[a] == ranks[z]:
                continue
            i, j = (S[a], S[z]) if ranks[a] > ranks[z] else (S[z], S[a])
            others = [v for v in S if v not in (i, j)]
            for U in subsets(others):
                pair = (j, i) if (len(others) - len(U)) % 2 else (i, j)
                prefix = U + pair
                e = next(t for t in range(6)
                         if orders[b, p, False, t][:len(prefix)] == prefix)
                x = p * depth + 512 * e + b
                for scale in (1, 2, 3):
                    h = scale * (1 + 4 * x)
                    assert 0 <= h < faces and h not in changes
                    changes[h] = (len(U), pair[::-1] if scale == 3 else pair)

    moments = defaultdict(lambda: [0, 0, 0])
    for h in range(faces):
        y, scale = divmod(h, 4)
        x = y // scale if scale else y
        p, local = divmod(x % (3 * depth), depth)
        e, b = divmod(local, 512)
        order = orders[b, p, scale == 3, (e // 6 + e % 6) % 6]
        if h in changes:
            a, pair = changes[h]
            assert order[a:a + 2] == pair
            order = order[:a] + pair[::-1] + order[a + 2:]
        sums = moments[order]
        sums[0] += 1
        sums[1] += h
        sums[2] += h * h

    for S, ranks in games.items():
        wins = {i: 0 for i in S}
        for order, (count, linear, square) in moments.items():
            view = [i for i in order if i in S]
            for a, i in enumerate(view):
                # a opponents have h+1 smaller labels, the others have h.
                if len(S) == 2:
                    wins[i] += linear + a * count
                else:
                    wins[i] += square + a * linear + (a == 2) * count
        assert sum(wins.values()) == faces ** len(S)
        for i, rank in zip(S, ranks):
            delta = sum((rank > t) - (rank < t) for t in ranks)
            assert wins[i] == faces ** len(S) // len(S) + delta
    print(f"n=4 r=3: {faces} layers, {len(changes)} swaps, {len(games)} games")


def check_one_transfer():
    """Count directly on both sides of every switch, also for larger games."""
    players = tuple(range(6))
    games = list(subsets(players, 2, 5))
    tests = 0
    for size in range(2, 6):
        S = players[:size]
        R = S[2:]
        delta = {(T, i): 0 for T in games for i in T}
        for index, U in enumerate(subsets(R)):
            tail = tuple(v for v in players[2:] if v not in U)
            for scale in range(1, 16):
                h = scale * (1 + 16 * (12345 + index ** 2))
                sign = (1 + scale.bit_count() + len(R) - len(U)) % 2
                for d in (0, 1):
                    a = d ^ sign
                    order = U + (a, 1 - a) + tail
                    for T in games:
                        for i in T:
                            ways = prod(h + (order.index(v) < order.index(i))
                                        for v in T if v != i)
                            delta[T, i] += ways if d else -ways
        for (T, i), change in delta.items():
            assert change == (T == S) * ((i == 0) - (i == 1))
            tests += 1
    print(f"n=6 r=5: {tests} individual score changes checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check_full_construction()
    check_one_transfer()
