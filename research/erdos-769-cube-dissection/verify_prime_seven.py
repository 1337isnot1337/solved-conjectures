"""Verify disjoint integer cube tilings of the six-dimensional board of side seven."""
from collections import Counter
from itertools import product

# Each code encodes a large tile's six lower coordinates, least significant
# ternary digit first. Digits 0, 1, 2 denote coordinates 0, 4, 2.
CERTIFICATES = {
    44667: (
        0, 1, 3, 9, 22, 27, 31, 36, 46, 48, 81, 85, 94,
        96, 115, 118, 120, 121, 126, 138, 172, 243, 246, 247, 254, 256,
        276, 280, 282, 298, 324, 329, 333, 334, 337, 351, 352, 354, 367,
        390, 436, 441, 498, 526, 568,
    ),
    44863: (
        0, 1, 5, 10, 12, 27, 34, 40, 48, 85, 90, 100, 102,
        109, 112, 120, 124, 135, 175, 198, 243, 247, 256, 262, 264, 270,
        271, 273, 279, 284, 327, 331, 334, 338, 342, 351, 364, 366, 370,
        436, 495, 523, 597,
    ),
    46004: (
        0, 1, 3, 4, 9, 12, 16, 28, 32, 36, 37, 39, 81,
        82, 90, 91, 94, 102, 109, 111, 118, 122, 139, 189, 243, 244,
        256, 258, 270, 271, 274, 279, 282, 300, 307, 324, 327, 333, 336,
        337, 343, 351, 352, 356, 361, 363, 364, 409, 526, 603,
    ),
    44877: (
        0, 1, 3, 9, 16, 27, 28, 30, 38, 39, 40, 58, 81,
        82, 86, 91, 93, 94, 112, 114, 118, 120, 144, 243, 248, 252,
        256, 262, 271, 274, 276, 279, 282, 283, 324, 327, 328, 334, 337,
        339, 351, 355, 360, 372, 442, 498, 595, 607,
    ),
    44632: (
        0, 3, 7, 9, 12, 13, 28, 33, 39, 49, 82, 84, 93,
        99, 103, 108, 109, 112, 118, 122, 172, 198, 244, 249, 252, 253,
        265, 272, 273, 274, 279, 282, 283, 326, 327, 333, 334, 337, 352,
        363, 367, 369, 382, 417, 523, 597,
    ),
    44765: (
        0, 1, 3, 9, 16, 27, 32, 40, 42, 46, 82, 90, 94,
        110, 112, 118, 120, 121, 138, 166, 174, 243, 248, 252, 253, 255,
        271, 274, 276, 279, 284, 327, 328, 339, 351, 358, 364, 372, 406,
        418, 442, 567, 577, 603,
    ),
    45276: (
        0, 1, 3, 11, 13, 28, 33, 36, 37, 49, 66, 81, 90,
        95, 100, 109, 111, 119, 121, 139, 244, 252, 264, 270, 277, 282,
        283, 307, 328, 335, 336, 361, 373, 379, 405, 418, 435, 441, 490,
        570, 594, 606,
    ),
    45094: (
        0, 1, 3, 9, 16, 27, 28, 30, 38, 39, 40, 58, 81,
        82, 86, 91, 93, 94, 109, 112, 114, 118, 120, 144, 243, 248,
        252, 256, 262, 271, 274, 276, 279, 282, 283, 324, 327, 328, 334,
        337, 339, 351, 352, 355, 360, 372, 442, 498, 607,
    ),
    44723: (
        0, 1, 4, 9, 14, 27, 28, 30, 49, 64, 81, 82, 90,
        91, 93, 103, 108, 111, 115, 118, 120, 121, 165, 198, 245, 246,
        253, 255, 265, 271, 276, 279, 280, 283, 324, 327, 328, 336, 340,
        354, 361, 365, 369, 379, 414, 436, 525,
    ),
}


def cell_indices(origin, side):
    coordinates = [range(start, start + side) for start in origin]
    for point in product(*coordinates):
        index = 0
        for value in point:
            index = 7 * index + value
        yield index


def verify(codes):
    occupied = bytearray(7**6)
    counts = Counter()

    def place(origin, side):
        assert all(0 <= start <= 7 - side for start in origin)
        cells = list(cell_indices(origin, side))
        if any(occupied[cell] for cell in cells):
            return False
        for cell in cells:
            occupied[cell] = 1
        counts[side] += 1
        return True

    assert 0 in codes
    for code in codes:
        assert 0 <= code < 3**6
        origin = tuple((0, 4, 2)[code // 3**j % 3] for j in range(6))
        assert place(origin, 4 if code == 0 else 3)

    for anchor in product(range(3), repeat=6):
        options = ((0,), (5,), (2, 3))
        choices = [options[digit] for digit in anchor]
        for origin in product(*choices):
            if place(origin, 2):
                break

    counts[1] = occupied.count(0)
    assert sum(multiplicity * side**6 for side, multiplicity in counts.items()) == 7**6
    return counts


if __name__ == "__main__":
    assert set(count % 63 for count in CERTIFICATES) == set(range(0, 63, 7))
    assert max(CERTIFICATES) < 6**6
    for expected, codes in sorted(CERTIFICATES.items(), key=lambda item: item[0] % 63):
        counts = verify(codes)
        assert sum(counts.values()) == expected
        print(expected % 63, expected, *(counts[s] for s in range(1, 5)))
