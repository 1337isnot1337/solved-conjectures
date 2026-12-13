"""Exact finite checks for the crossed-coordinate and prime-factor arguments."""

from collections import defaultdict
from itertools import permutations, product
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def floor_root(n, k):
    lo, hi = 0, 1
    while hi**k <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def check_factors(n, r):
    cap = floor_root(n ** (r + 1), 2 * r)
    # If xy > cap, then z <= n // (cap + 1).
    bound = n // (cap + 1)
    triples = defaultdict(list)
    for y in range(isqrt(cap) + 1, bound + 1):
        for x in range(cap // y + 1, y + 1):
            for z in range(y, n // (x * y) + 1):
                triples[x * y * z].append((x, y, z))

    count = composite = ties = 0
    for a, choices in triples.items():
        if any(a % d == 0 for d in range((a + cap - 1) // cap, isqrt(a) + 1)):
            continue
        largest = max(z for x, y, z in choices)
        if largest ** (3 * r) > n ** (r + 1):
            continue
        optimizers = [(x, y, z) for x, y, z in choices if z == largest]
        ties += len(optimizers) > 1
        for x, y, z in optimizers:
            assert x**r > n and z ** (2 * r) < n ** (r - 1)
            assert prime(x) and prime(y)
            assert any(z % b == 0 and prime(z // b) for b in range(1, z // y + 1))
            count += 1
            composite += not prime(z)
    assert count
    print(f"r={r}, n={n}: {count} maximal triples, {composite} composite z, {ties} ties")
    return composite


def crossed(triples):
    by_color = defaultdict(list)
    for edge in triples:
        by_color[edge[2]].append(edge)
    graph = {}
    seen = set()
    for color, block in by_color.items():
        for a, b in permutations(block, 2):
            left = a[0], b[1]
            right = b[0], a[1]
            assert (left, right) not in graph
            for side, vertex in enumerate((left, right)):
                key = side, vertex, color
                assert key not in seen
                seen.add(key)
            graph[left, right] = a, b
    assert len(graph) == sum(len(v) * (len(v) - 1) for v in by_color.values())
    return graph


def check_cycles(p, r):
    # Additive Latin square. Use distinct primes even for equal labels across parts.
    triples = [(x, y, (x + y) % p) for x, y in product(range(p), repeat=2)]
    graph = crossed(triples)
    primes = [v for v in range(2, 200) if prime(v)]
    values = {e: prod(primes[i * p + v] for i, v in enumerate(e)) for e in triples}
    assert len(set(values.values())) == len(triples)
    adj = defaultdict(list)
    for (u, v), (a, b) in graph.items():
        adj[0, u].append((v, a, b))
        adj[1, v].append((u, b, a))

    def walk(side, v, visited, colors, left, right):
        for w, a, b in adj[side, v]:
            if a[2] in colors:
                continue
            if len(colors) == r - 1:
                if w == start:
                    yield left + [a], right + [b]
            elif (1 - side, w) not in visited:
                yield from walk(1 - side, w, visited | {(1 - side, w)},
                                colors | {a[2]}, left + [a], right + [b])

    count = 0
    for start in sorted(v for side, v in adj if side == 0):
        for left, right in walk(0, start, {(0, start)}, set(), [], []):
            assert len(set(left + right)) == 2 * r
            assert prod(values[e] for e in left) == prod(values[e] for e in right)
            count += 1
    assert count > 0
    print(f"p={p}, r={r}: {count} rooted directed rainbow cycles")


if __name__ == "__main__":
    assert sum(check_factors(n, r) for n, r in [(2**21, 4), (2**18, 6), (2**16, 8)])
    check_cycles(5, 4)
    check_cycles(7, 6)
