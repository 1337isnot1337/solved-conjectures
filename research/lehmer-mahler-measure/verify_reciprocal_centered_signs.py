"""Integer interval proof for simultaneous sign products on three reciprocal pairs."""

from functools import lru_cache
from itertools import product
from math import isqrt


UNIT = 1 << 32
GROUPS = ((1, False, 2), (1, True, 1), (2, False, 1), (2, True, 1))
SIGNS = tuple(product((-1, 1), repeat=3))
# Each product has eight factors, and each factor below is its squared modulus.
LIMIT = (63 * UNIT // 32) ** (2 * len(SIGNS) * sum(weight for _, _, weight in GROUPS))


@lru_cache(None)
def cosine(index, division):
    """Outward integer enclosure for UNIT*cos(pi*index/(2*division))."""
    index %= 4 * division
    if index > 2 * division:
        return cosine(4 * division - index, division)
    if index > division:
        lower, upper = cosine(2 * division - index, division)
        return -upper, -lower
    if index == 0:
        return UNIT, UNIT
    if index == division:
        return 0, 0
    # Evaluate the half-angle via a coarser dyadic mesh.
    lower, upper = cosine(index, division // 2)
    low_radicand = (UNIT + lower) * UNIT
    high_radicand = (UNIT + upper) * UNIT
    low_root = isqrt(low_radicand // 2)
    high_root = isqrt(high_radicand // 2)
    return low_root, high_root + (2 * high_root**2 < high_radicand)


@lru_cache(None)
def coordinate(index, division, level, imaginary):
    """For each reciprocal pair, the sign-sum term is 2 cos or 2i sin."""
    low = level * index
    high = level * (index + 1)
    if imaginary:
        # sin(t)=cos(pi/2-t). The interval can contain the maximum at pi/2.
        low, high = division - high, division - low
    endpoints = [cosine(low, division), cosine(high, division)]
    if low <= 0 <= high:
        endpoints.append((UNIT, UNIT))
    return 2 * min(x[0] for x in endpoints), 2 * max(x[1] for x in endpoints)


def product_bound(cell, division):
    joint = 1
    for k, imaginary, weight in GROUPS:
        terms = [coordinate(index, division, k, imaginary) for index in cell]
        group = 1
        for signs in SIGNS:
            lo = hi = 0 if imaginary else UNIT
            for sign, (left, right) in zip(signs, terms):
                if sign == 1:
                    lo += left
                    hi += right
                else:
                    lo -= right
                    hi -= left
            squared = max(abs(lo), abs(hi)) ** 2
            if imaginary:
                squared += UNIT**2
            group *= squared
        joint *= group**weight
    return joint


def main():
    # Independent reflections of the angles and their translates by pi
    # only permute the signs within each product. Sort the three coordinates.
    cells = [(0, 0, 0)]
    division = 1
    while cells:
        unresolved = [c for c in cells if product_bound(c, division) >= LIMIT]
        print(division, len(cells), len(unresolved))
        if not unresolved:
            return
        if division >= 512:
            raise AssertionError("unresolved angle cell")
        cells = []
        for box in unresolved:
            for shifts in product((0, 1), repeat=3):
                sub = tuple(2*u+v for u, v in zip(box, shifts))
                if sub[0] <= sub[1] <= sub[2]:
                    cells.append(sub)
        division *= 2


if __name__ == "__main__":
    main()
