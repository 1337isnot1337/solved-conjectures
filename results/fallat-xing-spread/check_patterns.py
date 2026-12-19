#!/usr/bin/env python3
"""Check nine four-row obstructions for the negative Fallat–Xing range.

Each tuple gives the right endpoint in 32nds and two lower bounds
in thousandths. Left endpoints are the preceding right endpoints or zero.
Only integer arithmetic is used.
"""


def extend(rows, word):
    return [row + bit for row, bit in zip(rows, word)] + [word]


overlap = ["101", "011", "110"]
chain = ["110", "100", "000"]

# (mask, intervals)
cases = {
    "overlap-high": (extend(overlap, "1001"), [
        (8, 0, 476), (10, 170, 457), (12, 229, 440), (14, 295, 425),
        (16, 369, 411), (20, 449, 389), (24, 628, 371), (32, 808, 347),
    ]),
    "overlap-low": (extend(overlap, "1000"), [(16, 541, 234), (32, 745, 0)]),
    "overlap-isolated": (extend(overlap, "0000"), [(32, 999, 732)]),
    "310": (["1110", "1100", "1000", "0001"], [
        (16, 0, 569), (20, 267, 568), (24, 331, 568), (26, 389, 567),
        (28, 416, 567), (30, 441, 567), (31, 463, 567), (32, 474, 566),
    ]),
    "220": (["1100", "1000", "0011", "0010"], [(32, 618, 0)]),
    "301": (["1110", "1100", "1000", "0000"], [(32, 541, 532)]),
    "211": (["1100", "1000", "0010", "0000"], [(32, 541, 437)]),
    "double-high": (extend(chain, "1101"), [(32, 618, 0)]),
    "double-low": (extend(chain, "1000"), [(16, 573, 0), (32, 666, 0)]),
}


def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * entry * det([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, entry in enumerate(matrix[0]))


def certify(rows, k, sign, bound):
    if not bound:
        return
    # Positive multiple of bound/1000 I - sign (J/(2-k/32) - H).
    d = 64 - k
    matrix = [[(i == j) * bound * d - 1000 * sign * (32 - d * int(bit))
               for j, bit in enumerate(row)] for i, row in enumerate(rows)]
    minors = [det([row[:r] for row in matrix[:r]]) for r in range(5)]
    assert all(minors), (rows, k, sign, bound, minors)
    assert sum(a*b < 0 for a, b in zip(minors, minors[1:])) >= 2


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = 0
    for rows, intervals in cases.values():
        assert len(rows) == 4 and all(len(row) == 4 for row in rows)
        assert list(map(''.join, zip(*rows))) == rows
        left = 0
        for right, x, y in intervals:
            assert left < right <= 32 and min(x, y) >= 0
            certify(rows, left, 1, x)
            certify(rows, right, -1, y)
            # x^2 + (1-g/2)y^2 > 10^6 (1+g)(2+g)/16 at g = right/32.
            assert 256 * (64*x*x + (64-right)*y*y) > 10**6 * (32+right)*(64+right)
            left = right
            total += 1
        assert left == 32
    print(f"Certified {len(cases)} masks on {total} rational intervals.")


if __name__ == "__main__":
    main()
