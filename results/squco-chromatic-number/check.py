#!/usr/bin/env python3
"""Check the 16 half-conics of Theorem 2. Python standard library only.

For each prime q the program rebuilds the half S from its number, marks every
point of PG(2,q) on every secant of c(S), and checks that the points outside
c(S) on no secant are exactly the image of c(S) under the linear map L.
For q = 43 it repeats the check with the vectors of F_43^3 themselves.

The table must contain exactly the prime powers q = 3 mod 4 with 43 <= q < 191.
Every failed condition raises an error, also under "python3 -O".
"""
from itertools import combinations


class CheckError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


HALVES = {
    43: 0x676, 47: 0x4a0, 59: 0x3d8, 67: 0x13e66, 71: 0x34ee6, 79: 0x35c32,
    83: 0x1f42fe, 103: 0x107739c, 107: 0x634762, 127: 0x65aec90a,
    131: 0xc09a8be4, 139: 0x1487cee80, 151: 0x5fa457684, 163: 0x2ec4e0e14,
    167: 0x217fcaa1116, 179: 0x1dd7fc326544,
}


def required_values():
    """Prime powers q = 3 mod 4 with 43 <= q < 191, by smallest prime factor."""
    values = []
    for q in range(43, 191, 4):
        p = next(d for d in range(2, q + 1) if q % d == 0)
        rest = q
        while rest % p == 0:
            rest //= p
        if rest == 1:
            values.append(q)
    return values


def half(q, number):
    """Return S as pairs (s, t); infinity is (0, 1)."""
    inf = q

    def g(t):
        if t == inf:
            return q - 1
        return inf if t == 1 else (1 + t) * pow(1 - t, -1, q) % q

    seen, chosen, index = set(), [], 0
    for t in range(q):
        if t in seen:
            continue
        orbit = [t]
        while (u := g(orbit[-1])) != t:
            orbit.append(u)
        require(len(orbit) == 4, f"q = {q}: orbit of length {len(orbit)}")
        seen.update(orbit)
        bit = number >> index & 1
        chosen += [orbit[bit], orbit[bit + 2]]
        index += 1
    require(len(seen) == q + 1 and index == (q + 1) // 4, f"q = {q}: wrong orbits")
    require(number >> index == 0, f"q = {q}: number has too many bits")
    require(len(set(chosen)) == (q + 1) // 2, f"q = {q}: wrong size of the half")
    return [(0, 1) if t == inf else (1, t) for t in chosen]


def cone_map(v, q):
    x, y, z = v
    return ((x - 2 * y + z) % q, (x - z) % q, (x + 2 * y + z) % q)


def check_plane(q, number):
    inverse = [0] + [pow(a, -1, q) for a in range(1, q)]

    def normal(v):
        lead = v[0] or v[1] or v[2]
        i = inverse[lead]
        return (v[0] * i % q, v[1] * i % q, v[2] * i % q)

    s = {normal((a * a % q, a * b % q, b * b % q)) for a, b in half(q, number)}
    require(len(s) == (q + 1) // 2, f"q = {q}: repeated conic points")
    require(all((x + z) % q for x, _, z in s), f"q = {q}: x + z = 0 meets the half")
    covered = set(s)
    for (a, b, c), (d, e, f) in combinations(sorted(s), 2):
        for m in range(1, q):
            covered.add(normal(((a + m * d) % q, (b + m * e) % q, (c + m * f) % q)))
    plane = {(1, y, z) for y in range(q) for z in range(q)}
    plane |= {(0, 1, z) for z in range(q)} | {(0, 0, 1)}
    require(len(plane) == q * q + q + 1 and covered <= plane, f"q = {q}: wrong plane")
    require(plane - covered == {normal(cone_map(v, q)) for v in s},
            f"q = {q}: the points on no secant are not the image of the half")
    return s


def check_vectors(q, s):
    near = {(m * x % q, m * y % q, m * z % q) for x, y, z in s for m in range(1, q)}
    within_two = {(0, 0, 0)} | near
    for a, b, c in near:
        within_two.update(((a + d) % q, (b + e) % q, (c + f) % q) for d, e, f in near)
    far = q ** 3 - len(within_two)
    image = {cone_map(v, q) for v in near}
    require(far == len(near) == len(image) and not image & within_two,
            f"q = {q}: the vectors at distance at least three are not the image")
    print(f"q = {q}: degree {len(near)}, distance at most two {len(within_two) - 1}, "
          f"distance at least three {far}")


def main():
    require(sorted(HALVES) == required_values(), "the table does not have the required q")
    for q, number in HALVES.items():
        s = check_plane(q, number)
        print(f"q = {q}: half with {len(s)} points passes")
        if q == 43:
            check_vectors(q, s)
    print(f"All {len(HALVES)} halves pass.")


if __name__ == "__main__":
    main()
