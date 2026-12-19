"""Cross-check the four-edge obstruction with exact integer products."""

from itertools import combinations, count
from math import isqrt, prod


def primes():
    for n in count(2):
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n


def labels(edges):
    """Different coordinates get disjoint alphabets of primes."""
    pool = primes()
    values = {(i, x): next(pool) for i, col in enumerate(zip(*edges)) for x in sorted(set(col))}
    return [prod(values[i, x] for i, x in enumerate(edge)) for edge in edges]


def collision(edges, size):
    seen = {}
    numbers = labels(edges)
    for ids in combinations(range(len(edges)), size):
        value = prod(numbers[i] for i in ids)
        if value in seen:
            return seen[value], ids
        seen[value] = ids
    return None


def check_trade(left, right):
    assert len(set(left + right)) == 8
    assert list(map(sorted, zip(*left))) == list(map(sorted, zip(*right)))
    products = labels(left + right)
    assert prod(products[:4]) == prod(products[4:])


def parameters(p, rows, coset):
    a, b, c, d = rows
    assert (a + c - b - d) % p == 0 and len(set(rows)) == 4
    ratios = (1, d * pow(b, -1, p), a * d * pow(b * c, -1, p), a * pow(c, -1, p))
    for h in range(1, p):
        y = [(a + c + r * h) % p for r in ratios]
        z = [x * (v - x) % p for x, v in zip(rows, y)]
        if set(z) <= coset:
            yield list(zip(rows, y, z)), list(zip(rows[-1:] + rows[:-1], y, z[1:] + z[:1]))


def check_field(p):
    squares = {x * x % p for x in range(1, p)}
    nonsquares = set(range(1, p)) - squares
    pairs = {}
    for a, c in combinations(sorted(squares), 2):
        key = (a + c) % p
        if key in pairs:
            b, d = pairs[key]
            break
        pairs[key] = a, c
    else:
        raise AssertionError("No additive collision")
    hits = 0
    for left, right in parameters(p, [a, b, c, d], nonsquares):
        if hits < 3:
            for x, y, z in left + right:
                assert x in squares and (y - x) % p in nonsquares and z == x * (y - x) % p
            check_trade(left, right)
        hits += 1
    assert p - 16 * (hits + 5) <= 0 or (p - 16 * (hits + 5)) ** 2 <= 48**2 * p
    print(f"q={p}, rows={a,b,c,d}, parameters={hits}")


def main():
    # Two matching edges in the last coordinate have been identified.
    left = [(0, 0, 0), (1, 1, 0), (2, 2, 2), (3, 3, 3)]
    right = [(0, 1, 2), (1, 0, 3), (2, 3, 0), (3, 2, 0)]
    check_trade(left, right)
    edges = left + right
    assert all(sum(x == y for x, y in zip(a, b)) <= 1 for a, b in combinations(edges, 2))
    assert all(collision(edges, k) is None for k in (2, 3))
    assert collision(edges, 4) is not None

    # Exhaust every two-, three- and four-edge product in a small field.
    p = 13
    q = {i * i % p for i in range(1, p)}
    edges = [(x, (x + w) % p, x * w % p) for x in q for w in set(range(1, p)) - q]
    assert all(collision(edges, k) is None for k in (2, 3))
    assert collision(edges, 4) is not None
    for p in (97, 257, 65537):
        check_field(p)


if __name__ == "__main__":
    main()
