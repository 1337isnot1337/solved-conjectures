"""Check a finite model for the three/four deletion question. Python 3.12."""
from hashlib import sha256
from itertools import combinations_with_replacement
from math import isqrt

p = 1033
assert p % 6 == 1 and all(p % d for d in range(2, isqrt(p) + 1))
omega = next(t for t in range(2, p) if pow(t, 3, p) == 1)
zero = (0, 0)


def point(t):
    return t, pow(t, -1, p)


def negative(z):
    return -z[0] % p, -z[1] % p


def add(x, y):
    return (x[0] + y[0]) % p, (x[1] + y[1]) % p


# One reproducible orientation per six-element orbit.
chosen = set()
for t in range(1, p):
    orbit = {point(t * omega**j % p) for j in range(3)}
    opposite = {negative(x) for x in orbit}
    if t == min(x[0] for x in orbit | opposite):
        chosen.update(orbit if sha256(str(t).encode()).digest()[0] % 2 else opposite)
curve = {point(t) for t in range(1, p)}
assert len(chosen) == (p - 1) // 2
assert chosen | {negative(x) for x in chosen} == curve

basis = chosen | {zero}
pairs = {add(a, b) for a, b in combinations_with_replacement(basis, 2)}
assert len(pairs) == len(basis) * (len(basis) + 1) // 2
assert curve <= pairs
strict_pairs = pairs - basis
assert strict_pairs.isdisjoint(map(negative, strict_pairs))

# For each target, count up to four distinct possible first terms of a
# three-term sum from chosen. Use one p-bit word per first coordinate.
mask = (1 << p) - 1
rows = [0] * p
for x, y in strict_pairs:
    rows[x] |= 1 << y
levels = [[0] * p for _ in range(4)]
for a, b in chosen:
    for x, row in enumerate(rows):
        i = (a + x) % p
        bits = ((row << b) | (row >> (p - b))) & mask
        for layer in levels:
            old = layer[i]
            layer[i] = old | bits
            bits &= old

assert all(not (levels[0][x] >> y & 1) for x, y in curve)
covered = [sum(row.bit_count() for row in layer) for layer in levels]
assert covered[3] == p**2 - len(curve)
print(f"p={p}, omega={omega}, basis size={len(basis)}, pair sums={len(pairs)}")
print(f"Targets with at least 1, 2, 3, 4 possible first terms: {covered}")
