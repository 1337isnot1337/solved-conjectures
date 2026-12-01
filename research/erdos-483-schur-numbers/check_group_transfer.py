"""Construct and check the finite abelian transfer, including modular wraps."""

from itertools import product
from math import prod


def lift(moduli, levels, source_colour):
    """Return the cyclic colour table, leaving zero uncoloured."""
    powers = [n**levels for n in moduli]
    bases = [3 * a - 1 for a in powers]
    order = prod(bases)
    colours = [None] * order
    for x in range(1, order):
        modulus = 1
        previous = 0
        digits = []
        for index, (a, base) in enumerate(zip(powers, bases)):
            next_modulus = modulus * base
            centred = x % next_modulus
            if 2 * centred > next_modulus:
                centred -= next_modulus
            if 3 * abs(centred) > next_modulus:
                colours[x] = ("middle third", index)
                break
            digit, remainder = divmod(centred - previous, modulus)
            assert remainder == 0 and abs(digit) < a
            digits.append(digit % a)
            previous, modulus = centred, next_modulus
        else:
            for level in range(levels):
                image = tuple(digit % n for digit, n in zip(digits, moduli))
                if any(image):
                    colours[x] = ("group", level, source_colour(image))
                    break
                digits = [digit // n for digit, n in zip(digits, moduli)]
            assert colours[x] is not None
    return colours


def check_cyclic(colours):
    """Check all translates of each colour class using cyclic bit shifts."""
    order = len(colours)
    mask = (1 << order) - 1
    classes = {}
    for x, colour in enumerate(colours[1:], 1):
        classes[colour] = classes.get(colour, 0) | (1 << x)
    for x, colour in enumerate(colours[1:], 1):
        bits = classes[colour]
        translated = ((bits << x) & mask) | (bits >> (order - x))
        assert bits & translated == 0, (order, x, colour)
    return len(classes)


def coordinate_colour(vector):
    return next((i, v) for i, v in enumerate(vector) if v)


def cubic_cosets():
    """Three sum-free multiplicative cosets in the additive group of GF(16)."""
    table = {}
    element = 1
    for exponent in range(15):
        table[element] = exponent % 3
        element <<= 1
        if element & 16:
            element ^= 0b10011  # X^4 + X + 1
    assert set(table) == set(range(1, 16))
    for a, b in product(table, repeat=2):
        if a != b and table[a] == table[b]:
            assert table[a ^ b] != table[a]

    def colour(vector):
        return table[sum(v << i for i, v in enumerate(vector))]

    return colour


if __name__ == "__main__":
    cases = [
        ((2,), 3, coordinate_colour),
        ((3,), 2, coordinate_colour),
        ((2, 2), 2, coordinate_colour),
        ((2, 3), 2, coordinate_colour),
        ((2, 4), 2, coordinate_colour),
        ((2, 2, 2), 1, coordinate_colour),
        ((2, 2, 2, 2), 1, cubic_cosets()),
        ((2, 2, 2, 2), 2, cubic_cosets()),
    ]
    for moduli, levels, source_colour in cases:
        colours = lift(moduli, levels, source_colour)
        used = check_cyclic(colours)
        print(f"group {moduli}, t={levels}, cyclic order {len(colours)}, {used} colours")
