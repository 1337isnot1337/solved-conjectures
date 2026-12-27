"""Count all allocations of copies in both instances, including disposal."""
from itertools import product
from math import comb


def value(row, bundle):
    return sum(v * k for v, k in zip(row, bundle, strict=True))


def utilities(rows, x):
    return tuple(value(row, b) for row, b in zip(rows, x, strict=True))


def efx(rows, x):
    for row, own in zip(rows, x, strict=True):
        for bundle in x:
            total = value(row, bundle)
            for unit, k in zip(row, bundle, strict=True):
                if k and value(row, own) < total - unit:
                    return False
    return True


def splits(m):
    for a in range(m + 1):
        for b in range(m + 1 - a):
            for c in range(m + 1 - a - b):
                yield a, b, c


def check(m, rows, old, floor, full_value):
    supply = (m, 1, 2)
    complete = ((0, 1, 0), (m//2, 0, 1), (m//2, 0, 1))
    assert utilities(rows, old) == floor and efx(rows, old)
    assert tuple(map(sum, zip(*old))) == (m, 1, 1)
    assert tuple(map(sum, zip(*complete))) == supply
    assert utilities(rows, complete) == full_value and efx(rows, complete)
    count, full, meeting = 0, 0, 0
    for split in product(*(splits(k) for k in supply)):
        count += 1
        x = tuple(zip(*split))
        assigned = tuple(map(sum, split)) == supply
        full += assigned
        if all(u >= f for u, f in zip(utilities(rows, x), floor, strict=True)) and efx(rows, x):
            meeting += 1
            assert x == old and not assigned
    assert count == comb(m + 3, 3) * 4 * 10
    assert full == comb(m + 2, 2) * 3 * 6
    assert meeting == 1
    print(m, "A goods,", count, "allocations including disposal,", full, "complete")
    print("Only the original partial count allocation is EFX at all three floors.")
    print("Complete EFX witness utilities:", full_value)


def main():
    check(24, ((2, 29, 3), (2, 20, 19), (1, 75, 50)),
          ((14, 0, 0), (10, 0, 1), (0, 1, 0)), (28, 39, 75), (29, 43, 62))
    check(14, ((11, 89, 10), (2, 1, 11), (1, 45, 30)),
          ((8, 0, 0), (6, 0, 1), (0, 1, 0)), (88, 23, 45), (89, 25, 37))


if __name__ == "__main__":
    main()
