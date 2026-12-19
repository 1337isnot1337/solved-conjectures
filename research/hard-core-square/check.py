"""Small exact checks for the square-lattice disagreement identities.

Run with python3 check.py. The proofs do not depend on enumeration.
"""
from collections import Counter
from itertools import product
from math import comb


def sign(v):
    return 1 if sum(v) % 2 == 0 else -1


def neighbors(v, n):
    x, y = v
    return {((x + dx) % n, (y + dy) % n)
            for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]}


def closed(s, n):
    return s.union(*(neighbors(v, n) for v in s))


def components(s, n):
    left = set(s)
    while left:
        c = {left.pop()}
        while extra := (closed(c, n) & left):
            left -= extra
            c |= extra
        yield c


def torus_test():
    n = 4
    sites = set(product(range(n), repeat=2))

    def independent(rest):
        if not rest:
            yield set()
            return
        v = min(rest)
        yield from independent(rest - {v})
        for s in independent(rest - closed({v}, n)):
            yield s | {v}

    def weight(s):
        return 3 ** sum(sign(v) > 0 for v in s) * 2 ** sum(sign(v) < 0 for v in s)

    configs = [(s, weight(s), sum(map(sign, s))) for s in independent(sites)]
    z = sum(w for s, w, m in configs)
    total_m = sum(w * m for s, w, m in configs)
    total_n = sum(w * len(s) for s, w, m in configs)
    mixed = sum(w * m * len(s) for s, w, m in configs)
    squared = sum(w * m * m for s, w, m in configs)
    moments = Counter()
    for (s, w, _), (t, u, _) in product(configs, repeat=2):
        for c in components(s ^ t, n):
            moments[frozenset(c)] += w * u
    signed = unsigned = 0
    local = Counter()
    for c, mass in moments.items():
        k, delta = len(c), sum(map(sign, c))
        exterior = sites - closed(c, n)
        ext_z = sum(w for s, w, _ in configs if s <= exterior)
        assert mass == 2 * weight(c) * ext_z**2
        signed += k * delta * mass
        unsigned += k * k * mass
        local[abs(k * delta)] += k * delta * mass
    assert signed == 2 * (mixed * z - total_m * total_n)
    assert unsigned == 2 * (squared * z - total_m**2)
    acc = 0
    for cap in sorted(local):
        acc += local[cap]
        assert abs(acc) <= 5 * cap * total_m * z
    print(f"{len(configs)} states, {len(configs)**2} ordered pairs,"
          f" {len(moments)} component probabilities and both derivatives verified")


def strips(p, r, a, b):
    lengths = [3] * (p * r) + [2] + [1] * ((p + 1) * r)
    width = (6 * p + 2) * r + 6
    n = width + 8
    box = set(product(range(width), range(5)))
    rim = {(x, y) for x, y in box if x in (0, width - 1) or y in (0, 4)}
    x, holes = 2, set()
    z, zh = 1, 1
    for length in lengths:
        interval = {(i, 2) for i in range(x, x + length)}
        holes |= interval
        x += length + 1

        def local_z(a, b):
            ans = 0
            for bits in product(range(2), repeat=length):
                if any(u * v for u, v in zip(bits, bits[1:])):
                    continue
                wt = 1
                for v, used in zip(sorted(interval), bits):
                    if used:
                        wt *= a if sign(v) > 0 else b
                ans += wt
            return ans

        z *= local_z(a, b)
        zh *= local_z(b, a)
    assert x == width - 1 and z > zh
    target = closed(box, n) - holes
    allowed = {v for v in target if closed({v}, n) <= target}
    forced = set()
    for v in target:
        options = closed({v}, n) & allowed
        assert options
        if len(options) == 1:
            forced |= options
    assert forced == rim and len(list(components(rim, n))) == 1
    pending = target - closed(rim, n)
    assert len(pending) == (2 * p + 1) * r
    choices = []
    for v in sorted(pending):
        options = sorted(closed({v}, n) & allowed)
        assert len(options) == 2 and all(sign(w) == -sign(v) for w in options)
        choices.append(options)
    singles = allowed - rim - set().union(*choices)
    assert len(singles) == 4 and sum(map(sign, singles)) == 0
    assert all(neighbors(v, n) & rim for v in allowed - rim)
    assert len(allowed) == len(rim) + 2 * len(choices) + 4
    # Count all admissible shapes by size and signed imbalance.
    counts = Counter({(len(rim), 0): 1})
    for group in choices + [[v] for v in singles]:
        out = Counter()
        for (size, delta), mult in counts.items():
            for j in (1, 2) if len(group) == 2 else (0, 1):
                out[size + j, delta + j * sign(group[0])] += mult * comb(len(group), j)
        counts = out
    assert sum(counts.values()) == 16 * 3 ** len(choices)
    sums = Counter()
    for (k, delta), mult in counts.items():
        evens, odds = (k + delta) // 2, (k - delta) // 2
        sums[k] += mult * k * delta * (a**evens * b**odds + b**evens * a**odds)
    assert all(v < 0 for v in sums.values())
    print(f"{width} by 5, activities {a},{b}: {sum(counts.values())} shapes,"
          f" strict negative sign in all {len(sums)} size groups")


if __name__ == "__main__":
    torus_test()
    for params in [(3, 1, 4, 3), (3, 2, 4, 3), (3, 4, 5, 4), (7, 1, 2, 1)]:
        strips(*params)
