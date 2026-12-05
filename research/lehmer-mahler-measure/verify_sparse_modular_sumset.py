"""Replay the finite coefficient-module collision at small exact inputs."""

from itertools import product


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def reduce_polynomial(poly, modulus):
    """Remainder over Z by a monic polynomial."""
    remaining = list(poly)
    while len(remaining) >= len(modulus):
        high = remaining[-1]
        shift = len(remaining) - len(modulus)
        for j, coefficient in enumerate(modulus):
            remaining[shift + j] -= high * coefficient
        remaining.pop()
    return remaining


def replay(p, m, step, relation, minimal):
    support = {i for i, c in enumerate(relation) if c}
    assert all(relation[i] % p for i in support)
    assert minimal[-1] == 1 and abs(minimal[0]) == 1
    assert all(x % p == 0 for x in reduce_polynomial(relation, minimal))
    powered = [1]
    for _ in range(m):
        powered = multiply(powered, relation)
    old = {0}
    for _ in range(m * (step - 1)):
        old = {x + y for x in old for y in support}
    new = old
    for _ in range(m):
        new = {x + y for x in new for y in support}
    exponents = sorted(new)
    assert m * (len(new) - len(old)) < len(new)
    modulus = p**m
    inv = pow(powered[-1], -1, modulus)
    # A zero high coefficient after each pivot gives a canonical representative.
    translates = sorted(old, reverse=True)
    seen = {}
    vanishing = 0
    for words_read, digits in enumerate(product(range(p), repeat=len(exponents)), start=1):
        coefficients = [0] * (exponents[-1] + 1)
        for i, a in zip(exponents, digits):
            coefficients[i] = a
        canonical = coefficients.copy()
        for shift in translates:
            scalar = canonical[shift + len(powered) - 1] * inv % modulus
            for j, a in enumerate(powered):
                canonical[shift + j] = (canonical[shift + j] - scalar * a) % modulus
        key = tuple(canonical)
        if key in seen:
            difference = [x - y for x, y in zip(coefficients, seen[key])]
            assert any(difference) and max(map(abs, difference)) < p
            value = reduce_polynomial(difference, minimal)
            assert all(x % modulus == 0 for x in value)
            if not any(value):
                vanishing += 1
                continue
            print(f"p={p}, valuation at least {m}, sumsets {len(old)} -> {len(new)}, "
                  f"{words_read} words, {vanishing} vanishing collisions, auxiliary at the unit {tuple(value)}")
            return
        seen[key] = coefficients
    raise ArithmeticError("No collision")


if __name__ == "__main__":
    # A root of X^3 + X^2 - 1 and roots of X^2 - pX - 1, respectively.
    replay(2, 2, 3, [1, 0, 1, 1], [-1, 0, 1, 1])
    for prime in (3, 5):
        replay(prime, 2, 2, [1, 0, prime - 1], [-1, -prime, 1])
