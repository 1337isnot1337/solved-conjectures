"""Finite tests for the arithmetic and quantifiers in FORBIDDEN-SUMS.md."""

from itertools import combinations, product
from math import prod


def digits(x, base, length):
    return tuple((x // base**i) % base for i in range(length))


def check_large_block(moduli, p):
    weights = [prod(moduli[:i]) for i in range(len(moduli))]
    d = 1
    while p**d < prod(moduli):
        d += 1
    group = list(product(*(range(m) for m in moduli)))

    def encode(a):
        return digits(sum(x*y for x, y in zip(a, weights)), p, d)

    # Enumerate the allowed corrections independently of the summands.
    errors = set()
    for counts in product(range(3), repeat=len(moduli)):
        correction = -sum(a*m*w for a, m, w in zip(counts, moduli, weights))
        z = digits(correction % (p**d), p, d)
        for carry in product(range(4), repeat=d-1):
            errors.add(tuple((u+v) % p for u, v in zip(z, (0,) + carry)))

    for x, y, c in product(group, repeat=3):
        total = tuple((i+j+k) % m for i, j, k, m in zip(x, y, c, moduli))
        err = tuple((a-b-e-f) % p for a, b, e, f in
                    zip(encode(total), encode(x), encode(y), encode(c)))
        assert err in errors
    return len(group)**3


def check_quotient():
    # Two successive layers of (Z/9Z)^2. The lower two paths can
    # have different parents, and every translate must be covered.
    v = list(product(range(3), repeat=2))
    pairs = list(combinations(v, 2))
    maps = [(1, 0), (0, 1), (1, 1)]
    target = {(i, j) for i, j in v if any((a*i+b*j) % 3 == 0 for a, b in maps)}
    assert len(target) == 7
    for left, right, incoming in product(pairs, pairs, v):
        assert any(tuple((i+j+c) % 3 for i, j, c in zip(x, y, incoming)) in target
                   for x, y in product(left, right))

    # Test propagating an actual carry rather than a field sum.
    for a, b, c in product(range(9), repeat=3):
        digit = (a % 3 + b % 3 + c % 3)
        higher = (a//3 + b//3 + c//3 + digit//3) % 3
        assert digit % 3 + 3*higher == (a+b+c) % 9
    return len(pairs)**2 * len(v)


if __name__ == "__main__":
    triples = sum(check_large_block(ms, p) for ms, p in
                  [((4, 5), 3), ((3, 6), 5), ((2, 2, 4), 2)])
    print(f"Checked {triples} mixed-radix triples, {check_quotient()} translated "
          "pairs of child lists and 729 additions modulo nine.")
