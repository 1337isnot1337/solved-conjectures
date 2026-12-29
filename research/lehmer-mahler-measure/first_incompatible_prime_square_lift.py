"""Find the first three binary subset sums with no common lift modulo p squared."""

import argparse
import json
from math import isqrt
from typing import NamedTuple


class Point(NamedTuple):
    derivative: int
    carry: int
    word: int


def add_to_basis(basis, point, prime):
    """Keep actual word representatives for an affine basis over the prime field."""
    if not basis:
        basis.append(point)
        return
    first = basis[0]
    dx = (point.derivative - first.derivative) % prime
    dy = (point.carry - first.carry) % prime
    if dx == 0 and dy == 0:
        return
    if len(basis) == 1:
        basis.append(point)
        return
    second = basis[1]
    determinant = (second.derivative - first.derivative) * dy
    determinant -= (second.carry - first.carry) * dx
    if determinant % prime:
        basis.append(point)


def first_obstruction(prime, multiplier, max_width=None):
    if prime < 3 or prime % 2 == 0 or any(
        prime % divisor == 0 for divisor in range(3, isqrt(prime) + 1, 2)
    ):
        raise ValueError("prime must be an odd prime")
    a = multiplier % prime
    if not a:
        raise ValueError("multiplier must be nonzero modulo the prime")
    limit = 2 * prime if max_width is None else max_width
    if limit < 0:
        raise ValueError("max_width must be nonnegative")

    fibers = {0: [Point(0, 0, 0)]}
    power, derivative = 1, 0
    for site in range(limit):
        next_fibers = {s: list(basis) for s, basis in fibers.items()}
        bit = 1 << site
        for s, basis in fibers.items():
            next_s = (s + power) % prime
            carry_increment = (s + power - next_s) // prime
            merged = next_fibers.setdefault(next_s, [])
            for point in basis:
                included = Point(
                    (point.derivative + derivative) % prime,
                    (point.carry + carry_increment) % prime,
                    point.word | bit,
                )
                add_to_basis(merged, included, prime)
                if len(merged) == 3:
                    return site + 1, next_s, tuple(p.word for p in merged)
                if len(merged) == 2 and merged[0].derivative == merged[1].derivative:
                    first, second = merged
                    return site + 1, next_s, (first.word, second.word, second.word)
        derivative = (a * derivative + power) % prime
        power = (a * power) % (prime * prime)
        fibers = next_fibers
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("multiplier", type=int)
    parser.add_argument("--max-width", type=int)
    args = parser.parse_args()
    try:
        result = first_obstruction(args.prime, args.multiplier, args.max_width)
    except ValueError as exc:
        parser.error(str(exc))
    if result is None:
        print(json.dumps({"found": False, "through_width": args.max_width}))
        return
    width, endpoint, words = result
    subsets = [[i for i in range(width) if (word >> i) & 1] for word in words]
    print(json.dumps({"found": True, "width": width, "endpoint": endpoint, "subsets": subsets}))


if __name__ == "__main__":
    main()
