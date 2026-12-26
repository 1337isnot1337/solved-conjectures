"""Search for cyclic residue orders above the Fibonacci construction."""

import argparse
from math import gcd
from random import Random

from binary_blocks import fib
from residue_flips import residue_orbits


def fibonacci_example(dimension):
    size = 1 << (dimension - 1)
    return 2 * size, tuple(2 << i for i in range(dimension - 1)) + (2 * (size // 3) + 1,)


def coordinate_maximum(scale, weights, coordinate):
    """Check every open residue-order interval for one free coordinate."""
    differences = {0}
    for i, weight in enumerate(weights):
        if i != coordinate:
            differences = {(value + sign * weight) % scale
                           for value in differences for sign in (-1, 0, 1)}
    cuts = sorted(differences) + [scale]
    best = len(residue_orbits(scale, weights)), scale, weights
    doubled = tuple(2 * weight for weight in weights)
    for left, right in zip(cuts, cuts[1:]):
        candidate = doubled[:coordinate] + (left + right,) + doubled[coordinate + 1:]
        score = len(residue_orbits(2 * scale, candidate))
        if score > best[0]:
            divisor = gcd(2 * scale, *candidate)
            best = score, 2 * scale // divisor, tuple(weight // divisor for weight in candidate)
    return best, len(cuts) - 1


def search(dimension, restarts, seed):
    rng = Random(seed)
    scale, weights = fibonacci_example(dimension)
    best = len(residue_orbits(scale, weights)), scale, weights
    assert best[0] == fib(dimension + 2)
    intervals = 0
    starts = [(scale, weights)]
    while len(starts) <= restarts:
        denominator = 1 << (dimension + 10)
        candidate = tuple(rng.randrange(1, denominator) for _ in weights)
        try:
            residue_orbits(denominator, candidate)
        except ValueError:
            continue
        starts.append((denominator, candidate))

    for denominator, candidate in starts:
        current = len(residue_orbits(denominator, candidate)), denominator, candidate
        for _ in range(3):
            previous = current[0]
            for coordinate in range(dimension):
                current, visited = coordinate_maximum(*current[1:], coordinate)
                intervals += visited
            if current[0] == previous:
                break
        if current[0] > best[0]:
            best = current
    return best, intervals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=6)
    parser.add_argument("--through", type=int, default=9)
    parser.add_argument("--restarts", type=int, default=2)
    args = parser.parse_args()
    for q in range(args.start, args.through + 1):
        best, checked = search(q, args.restarts, 4066 + q)
        print(f"{q}: {checked} intervals, best {best[0]}, Fibonacci {fib(q+2)}, witness {best[1:]}", flush=True)
