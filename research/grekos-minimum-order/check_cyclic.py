"""Check the cyclic and ordinary sums for the genus-two example, using Python 3."""

from itertools import combinations_with_replacement

p = 41
q = p * p
N = q * q + q + 1

# Elements u + v sqrt(3) are stored as u + p*v, with 0 <= u,v < p.
assert pow(3, (p - 1) // 2, p) == p - 1


def add(x, y):
    return (x + y) % p + p * ((x // p + y // p) % p)


def neg(x):
    return (-x) % p + p * ((-(x // p)) % p)


def mul(x, y):
    u, v = x % p, x // p
    w, z = y % p, y // p
    return (u * w + 3 * v * z) % p + p * ((u * z + v * w) % p)


def power(x, n):
    result = 1
    while n:
        if n % 2:
            result = mul(result, x)
        x = mul(x, x)
        n //= 2
    return result


def inv(x):
    assert x
    return power(x, q - 2)


def plus(P, Q):
    """Addition on Y^2 = X^3 + c, with None for the identity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and add(y, v) == 0:
        return None
    if x == u:
        slope = mul(mul(3, mul(x, x)), inv(add(y, y)))
    else:
        slope = mul(add(v, neg(y)), inv(add(u, neg(x))))
    s = add(mul(slope, slope), neg(add(x, u)))
    t = add(mul(slope, add(x, neg(s))), neg(y))
    return s, t


squares = {mul(x, x): x for x in range(q)}


def logs(c, n):
    for x in range(q):
        z = add(power(x, 3), c)
        if z not in squares:
            continue
        generator = x, squares[z]
        table = {None: 0}
        point = generator
        while point is not None:
            assert point not in table
            table[point] = len(table)
            point = plus(generator, point)
        if len(table) == n:
            return table
    raise AssertionError("No generator of the required order")


a = 4 + p
assert all(power(a, (q - 1) // ell) != 1 for ell in (2, 3))
r, s = q - p + 1, q + p + 1
assert r * s == N
left, right = logs(mul(a, a), r), logs(a, s)


def image(x, y):
    i = left[mul(a, mul(x, x)), mul(a, y)]
    j = right[(power(inv(x), 2), mul(y, power(inv(x), 3))) if x else None]
    return i + r * (((j - i) * pow(r, -1, s)) % s)


C = set()
for x in range(q):
    z = add(mul(a, power(x, 6)), 1)
    if z in squares:
        y = squares[z]
        C.update((image(x, y), image(x, neg(y))))

assert len(C) == q + 1 and 0 not in C
assert C == {N - x for x in C} == {q * x % N for x in C}
U = {x for x in C if x + q * x % N + q**2 * x % N == N}
A = U | {0}
assert len(U) == 841 and U.isdisjoint(N - x for x in U)
pairs = {x + y for x, y in combinations_with_replacement(A, 2)}
residues = {x % N for x in pairs}
assert len(residues) == len(A) * (len(A) + 1) // 2
assert C <= pairs
strict = residues - A
assert strict.isdisjoint((-x) % N for x in strict)


def bitset(values):
    buf = bytearray((2 * N + 7) // 8)
    for v in values:
        buf[v // 8] |= 1 << (v % 8)
    return int.from_bytes(buf, "little")


# Count possible first summands for a three-term sum from U, up to four.
mask = (1 << N) - 1
pair_bits = bitset(strict)
levels = [0] * 4
for x in U:
    carry = ((pair_bits << x) | (pair_bits >> (N - x))) & mask
    for j in range(4):
        levels[j], carry = levels[j] | carry, levels[j] & carry
assert levels[0] == levels[-1] == mask ^ bitset(C)

# Independent ordinary-integer sumset with no cyclic rotation.
pair_bits = bitset(pairs)
triples = 0
for x in A:
    triples |= pair_bits << x
assert (triples | (triples >> N) | (triples >> (2 * N))) & mask == mask
assert triples >> N & 1
missing = (~triples) & mask
assert missing.bit_length() == 862085
print("modulus, basis size, modular pairs:", N, len(A), len(residues))
print("off-curve residues with four first terms:", levels[-1].bit_count())
print("ordinary holes below the modulus, last hole:", missing.bit_count(), missing.bit_length() - 1)
