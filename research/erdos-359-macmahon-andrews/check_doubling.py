"""Check the doubling rule against direct greedy construction and the OEIS prefix."""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import accumulate
from math import isqrt


def greedy(limit):
    covered = bytearray(limit + 1)
    terms = []
    for value in range(1, limit + 1):
        if covered[value]:
            continue
        terms.append(value)
        total = 0
        for term in reversed(terms):
            total += term
            if total > limit:
                break
            covered[total] = 1
    return terms


def check(terms, scale):
    old = terms[:bisect_right(terms, scale)]
    marks = list(accumulate(old, initial=0))
    holes = set(range(scale + 1, 2 * scale + 1))
    for end in range(1, len(marks)):
        first = bisect_right(marks, marks[end] - 2 * scale - 1, 0, end)
        stop = bisect_right(marks, marks[end] - scale - 1, first, end)
        holes.difference_update(marks[end] - marks[i] for i in range(first, stop))
    actual = set(terms[len(old):bisect_right(terms, 2 * scale)])
    predicted = holes.copy()
    if holes:
        first_new = min(holes)
        predicted.difference_update(first_new + marks[-1] - mark for mark in marks[:-1])
    assert predicted == actual
    assert 0 <= len(holes) - len(actual) <= isqrt(2 * scale)
    return len(holes), len(actual)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-scale", type=int, default=65536)
    args = parser.parse_args()
    if args.max_scale < 16:
        parser.error("maximum scale must be at least 16")
    terms = greedy(2 * args.max_scale)
    assert terms[:12] == [1, 2, 4, 5, 8, 10, 14, 15, 16, 21, 22, 25]
    scales = set(range(1, min(args.max_scale, 512) + 1))
    scales.update(1 << j for j in range(args.max_scale.bit_length()))
    scales.add(args.max_scale)
    for scale in sorted(scales):
        holes, atoms = check(terms, scale)
        if scale >= 512:
            print(f"scale={scale} holes={holes} new_terms={atoms} corrections={holes-atoms}")
