"""Check the two link constructions in two-markers.md through four low points.

A set is a bit mask. A family is the set of these masks. This is only a
small consistency test, separate from the proof for arbitrary orders.
"""
from itertools import product


def downsets(n):
    if n == 0:
        return [set(), {0}]
    previous = downsets(n - 1)
    point = 1 << (n - 1)
    return [a | {s | point for s in b} for a in previous for b in previous if b <= a]


def bits(s):
    while s:
        bit = s & -s
        yield bit
        s ^= bit


def cross(a, b, gap):
    return all(
        t.bit_count() - s.bit_count() < gap or any(s | x in a for x in bits(t & ~s))
        for s in a for t in b
    )


def verify(family):
    if 0 not in family or any(s ^ x not in family for s in family for x in bits(s)):
        raise ValueError("downset failure", family)
    if not cross(family, family, 2):
        raise ValueError("augmentation failure", family)


def check(n):
    systems = [a for a in downsets(n) if a and cross(a, a, 2)]
    equal = different = 0
    x, y = 1 << n, 2 << n
    for a, b in product(systems, repeat=2):
        if cross(a, b, 2) and cross(b, a, 2):
            equal += 1
            union = a | b
            unmarked = union | {s | bit for s in union for bit in bits(x - 1)}
            verify(unmarked | {s | x for s in a} | {s | y for s in b})
        if cross(a, b, 1) and cross(b, a, 3):
            different += 1
            verify(a | {s | x for s in b})
    print(n, len(systems), equal, different)


if __name__ == "__main__":
    print("points systems equal different")
    for size in range(5):
        check(size)
