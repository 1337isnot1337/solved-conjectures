"""Search for an odd disjoint union of two minimum-weight relations."""

from math import gcd


def has_witness(pairs):
    odd = set()
    for i, (a, b) in enumerate(pairs):
        for c, d in pairs[:i]:
            if not (a & c or b & d):
                odd.symmetric_difference_update({(a | c, b | d)})
    return bool(odd)


def check(n):
    modulus = (1 << n) - 1
    target = (n + 1) // 2
    seen = set()
    tested = 0
    for d in range(1, modulus):
        if d in seen or gcd(d, modulus) != 1:
            continue
        for representative in (d, pow(d, -1, modulus)):
            for i in range(n):
                seen.add((representative << i) % modulus)
        pairs = []
        for j in range(1, modulus):
            i = -d * j % modulus
            weight = i.bit_count() + j.bit_count()
            if weight < target:
                break
            if weight == target:
                pairs.append((i, j))
        else:
            if pairs:
                assert has_witness(pairs), (n, d)
                tested += 1
    return tested


if __name__ == "__main__":
    for degree in range(3, 14, 2):
        print(f"n={degree}: {check(degree)} orbits at the first valuation passed")
