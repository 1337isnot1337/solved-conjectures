"""Finite checks for the rounded degree bound. Run with python3 exact-lower.py."""
from itertools import product

PAIRS = [(0, 4), (1, 5), (2, 9), (3, 11), (6, 10), (7, 12), (8, 13)]
INDEX = range(3)


def block():
    assert sorted(x for pair in PAIRS for x in pair) == list(range(14))
    assert min(b-a for a, b in PAIRS) >= 4
    minima = []
    for start in (0, 1):
        # Even when both external links are available in the second parity,
        # at least one internal used link must join equal terminal sides.
        best = 14
        for labels in product((0, 1), repeat=7):
            side = {x: bit for bit, pair in zip(labels, PAIRS) for x in pair}
            best = min(best, sum(side[i] == side[i+1] for i in range(start, 13, 2)))
        minima.append(best)
    assert minima == [1, 1]
    return 2 * 2**7


def match(a, b, r):
    # Enumerate all off-diagonal integral three-by-three tables by row splits.
    # The unused counts in each spoke family must fit the triangle demands.
    target = set(product(INDEX, (0, 1)))
    for x in product(*(range(v+1) for v in r)):
        row = [a[i]-x[i] for i in INDEX]
        col = [b[i]-r[i]+x[i] for i in INDEX]
        if min(row+col) < 0 or sum(row) != sum(col):
            continue
        for left in product(*(range(v+1) for v in row)):
            if all(left[i-1]+row[i-2]-left[i-2] == col[i] for i in INDEX):
                target -= {(i, bit) for i, bit in target if x[i] == bit*r[i]}
                break
        if not target:
            return
    raise AssertionError((a, b, r, target))


def mesh():
    checked = 0
    # Derive the three remaining masses from the hub degrees, allowing
    # zero types at the outset. Units are 1/90 of the total.
    triples = [v for v in product(range(14), repeat=3) if sum(v) == 36]
    for a, b in product(triples, repeat=2):
        r = [a[i]+b[i]-18 for i in INDEX]
        assert sum(r) == 18 and min(r) >= 2 and max(r) <= 8
        match(a, b, r)
        checked += 1
    return checked


if __name__ == "__main__":
    print("Block side assignments", block())
    print("Labelled mass vectors", mesh())
