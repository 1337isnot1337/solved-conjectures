"""Exhaustive short-sum checks for finite stages of the symmetric construction."""

from functools import reduce
from itertools import combinations_with_replacement
from operator import add, neg, xor


def example(h, binary):
    plus = xor if binary else add
    inverse = (lambda x: x) if binary else neg
    base = 2 if binary else 16 * h
    powers = (base**i for i in range(4, 100))
    elements = {0}
    marks = []
    supports = []
    m = h - 1

    def total(row):
        return reduce(plus, row, 0)

    def block(length, target):
        row = [next(powers) for _ in range(length - 1)]
        row.append(plus(target, inverse(total(row))))
        assert total(row) == target
        assert elements.isdisjoint(row)
        elements.update(row)
        elements.update(map(inverse, row))
        return set(row)

    for z in (1, 2, 4):
        # Pick the low targets independently of the free high digits.
        assert all(total(row) != z for row in combinations_with_replacement(elements, h))
        block(h, z)
        support = block(2 * h - 1, 1)
        assert all(support.isdisjoint(old) for old in supports)
        supports.append(support)
        y = next(powers)
        marks.extend((b, y) for b in elements)
        elements.update((y, inverse(y)))

    # Two m-tuples give a short zero sum when one has the sum of
    # the negatives of the other. Their uncancelled lists must agree.
    reduced = {}
    required = {}
    for row in combinations_with_replacement(sorted(elements), m):
        s = total(row)
        tail = []
        for x in row:
            if inverse(x) in tail:
                tail.remove(inverse(x))
            else:
                tail.append(x)
        assert reduced.setdefault(s, tail) == tail
        if s in required:
            required[s].intersection_update(row)
        else:
            required[s] = set(row)

    # An m-sum can avoid b exactly when b is outside the intersection
    # of the supports of all rows with that sum.
    for b, y in marks:
        n = plus(b, y)
        for s, forced in required.items():
            if b in forced:
                continue
            other = plus(n, inverse(s))
            assert other not in required or b in required[other]
    print("F2" if binary else "Z", h, len(elements), len(reduced), len(marks))


if __name__ == "__main__":
    print("group h elements half_sums omissions")
    for order in (2, 3, 4):
        for exponent_two in (False, True):
            example(order, exponent_two)
