"""Exact arithmetic and small-position cross-checks for the 4-pair estimates."""

from fractions import Fraction as F
from functools import lru_cache


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def bounds():
    a = F(72, 25)
    b = a + 2
    c = a / (2 * (a + 1))
    m = a / b
    x = a * a / b
    g = c * a - 1
    z = b - (m - g * (x - 1)) / c
    early = g * (1 - 1 / x)
    late = c * (1 / z - 1 / b)
    require(1 < x < 3 < z < b and 0 < g < c, "intervals")
    require(early > F(283, 10000) and late > F(324, 10000), "rounding")
    require(early + late > (3 - a) / 2, "upper estimate")
    print(f"At {a}, the required lower mass is {early} + {late} > {(3-a)/2}.")


@lru_cache(None)
def losing(a, b, c):
    """Ordinary game recursion in least representatives modulo four.

    Coins 2 and 3 each lose to the other. A new smaller representative is
    adjoined, and all thresholds it lowers are updated before recursion.
    """
    for x in range(5, a, 4):
        y = min(b, 2 * x)
        if losing(x, y, min(c, x + y)):
            return False
    for y in range(6, b, 4):
        if losing(min(a, c + y), y, min(c, a + y)):
            return False
    for z in range(7, c, 4):
        y = min(b, 2 * z)
        if losing(min(a, z + y), y, z):
            return False
    return True


def game_table(n):
    table = {}
    for i in range(1, n + 1, 2):
        for j in range(2, n + 1, 2):
            a, c = 2 * i + 3, 2 * j + 3
            if max(a, c) >= 3 * min(a, c):
                continue
            hits = [
                k for k in range(min(i, j) + 1)
                if abs(a - c) < 4 * k + 6 and losing(a, 4 * k + 6, c)
            ]
            require(len(hits) <= 1, (i, j, hits))
            table[min(i, j), max(i, j)] = hits[0] if hits else None
    return table


def scan(n, direct):
    """Use the first unblocked color in increasing smaller endpoint order."""
    size = 3 * n + 4
    used = [0] * size
    cap = list(range(size))
    partner = [0] * size
    checked = 0
    for u in range(1, n + 1):
        for v in range(u + 1, 3 * u + 2, 2):
            free = ~(used[u] | used[v]) & ((1 << (min(cap[u], cap[v]) + 1)) - 1)
            k = (free & -free).bit_length() - 1 if free else None
            if (u, v) in direct:
                require(k == direct[u, v], (u, v, k, direct[u, v]))
                checked += 1
            if k is None:
                continue
            require(v - u <= 2 * k + 1, ("distance", u, v, k))
            used[u] |= 1 << k
            used[v] |= 1 << k
            if k == u:
                require(not partner[u] and not partner[v], ("repeat", u, v))
                partner[u], partner[v] = v, u
                cap[v] = u
        require(partner[u] > 0, ("incomplete", u))
        require(used[u] == (1 << (cap[u] + 1)) - 1, ("colors", u))
    require(checked == len(direct), "incomplete comparison")
    return [(2*u + 3, 2*v + 3) for u, v in enumerate(partner[:n + 1]) if u < v]


if __name__ == "__main__":
    bounds()
    reference = game_table(70)
    pairs = scan(500, reference)
    require(
        pairs[:7] == [(5, 11), (7, 13), (9, 19), (15, 33), (17, 43), (21, 51), (23, 57)],
        "published first pairs",
    )
    print(f"{len(reference)} cells agree across {losing.cache_info().currsize} game states.")
    print(f"{len(pairs)} pairs have smaller label at most 500. No limit inferred.")
