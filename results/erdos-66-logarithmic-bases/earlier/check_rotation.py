"""Exact low-dimensional checks for the carry boxes in the rotation proof.

The nested sets can be arbitrary for this identity. The tests do not address
discrepancy, the asymptotic estimates, or the choice of a prefix table.
"""

from collections import Counter
from itertools import product
from math import prod


def example(p, dimension, height):
    words = list(product(range(p), repeat=dimension))
    modulus = p**dimension
    step = [(i * i + 2 * i + 2) % p for i in range(dimension)]

    def integer(z):
        return sum(x * p**i for i, x in enumerate(z))

    def transform(z):
        return tuple((x + 2 * z[i - 1]) % p if i else x for i, x in enumerate(z))

    inverse = {transform(z): z for z in words}
    assert len(inverse) == modulus

    # Two nested parameters, changing in opposite directions.
    rows = {}
    for h in range(1, height + 1):
        rows[h] = {y for y in words if y[0] < max(1, p - h // 3)
                   and y[-1] < min(p, 1 + h // 2)
                   and y[1] == (y[0] ** 2 + y[-1]) % p}

    def translated(y, h):
        return tuple((x + h * t) % p for x, t in zip(inverse[y], step))

    members = [h * modulus + integer(translated(y, h))
               for h, row in rows.items() for y in row]
    direct = Counter(x + y for x, y in product(members, repeat=2))

    # Group by unshifted vector sum and high row sum, before guessing carries.
    groups = {}
    for h, j in product(rows, repeat=2):
        for x, y in product(rows[h], rows[j]):
            total = tuple((u + v) % p for u, v in zip(x, y))
            groups.setdefault((h + j, total), []).append((h, x))

    by_boxes = Counter()
    outgoing = Counter()
    for a in words:
        volume = 0
        for bits in product((0, 1), repeat=dimension):
            limits = tuple(digit - carry for digit, carry in zip(a, (0,) + bits))
            volume += prod(p - c - 1 if bit else c + 1 for c, bit in zip(limits, bits))
            for w in range(2, 2 * height + 1):
                target = transform(tuple((c - w * t) % p for c, t in zip(limits, step)))
                for h, x in groups.get((w, target), ()):
                    first = translated(x, h)
                    if tuple(digit > c for digit, c in zip(first, limits)) == bits:
                        by_boxes[(w + bits[-1]) * modulus + integer(a)] += 1
                        outgoing[bits[-1]] += 1
        assert volume == modulus

    assert min(outgoing[0], outgoing[1]) > 0
    assert direct == by_boxes
    print(p, dimension, height, len(members), len(direct), outgoing[0], outgoing[1])


if __name__ == "__main__":
    print("p dim height size distinct_sums no_final_carry final_carry")
    for params in [(3, 3, 7), (3, 4, 8), (5, 3, 9), (7, 3, 8)]:
        example(*params)
