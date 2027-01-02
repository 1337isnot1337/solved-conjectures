#!/usr/bin/env python3
"""Enumerate physical currents and all restrictions at a twelve-socket rim."""

from itertools import combinations


def main():
    size = 12
    prefix = [i % 2 for i in range(size)]
    for i, value in zip((0, 4, 8), (2, 3, 4)):
        prefix[i] = value
    word = [(prefix[i] - prefix[(i + 1) % size]) % 5 for i in range(size)]
    assert all(word) and sum(word) % 5 == 0
    feasible = bytearray(1 << size)

    def record(first, last, i, matched):
        if i == size - 1:
            if last != first:
                if (last - first) % 5 == word[i]:
                    matched |= 1 << i
                feasible[matched] = 1
            return
        for current in (1, 2, 3, 4):
            if current != last:
                mask = matched
                if (last - current) % 5 == word[i]:
                    mask |= 1 << i
                record(first, current, i + 1, mask)

    for first in (1, 2, 3, 4):
        record(first, first, 0, 0)
    for i in range(size):
        bit = 1 << i
        for mask in range(1 << size):
            if mask & bit and feasible[mask]:
                feasible[mask ^ bit] = 1
    assert all(feasible[mask] for mask in range(1 << size) if mask.bit_count() < 8)
    assert not feasible[(1 << 8) - 1]
    assert not feasible[-1]
    # Directly check the circular hull/window count used in the upper bound.
    width = 3
    windows = [{(start + j) % size for j in range(width)} for start in range(size)]
    for amount in range(1, width + 1):
        for positions in combinations(range(size), amount):
            count = sum(set(positions) <= w for w in windows)
            if count:
                gaps = [(positions[(j + 1) % amount] - positions[j] - 1) % size
                        for j in range(amount)]
                hull = size - max(gaps)
                assert count == width - hull + 1
    print("12 sockets: all restrictions through size 7 extend, eight consecutive pins fail")
    print("All eligible circular hull/window counts verified")


if __name__ == "__main__":
    main()
