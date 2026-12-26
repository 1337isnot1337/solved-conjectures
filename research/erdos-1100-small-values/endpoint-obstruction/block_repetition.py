"""Test lexicographic block repetition for coprime divisor adjacencies."""

import argparse
from collections import defaultdict
from itertools import pairwise
from random import Random

from extension_sweep import count


def subset_sums(weights):
    sums = [0]
    for w in weights:
        sums += [value + w for value in sums]
    return sums


def block_fibers(primary):
    fibers = defaultdict(list)
    for mask, value in enumerate(subset_sums(primary)):
        fibers[value].append(mask)
    return [fibers[value] for value in sorted(fibers)]


def fiber_statistics(fibers, secondary):
    secondary_sums = subset_sums(secondary)
    ordered = [sorted(fiber, key=secondary_sums.__getitem__) for fiber in fibers]
    extremes = [(fiber[0], fiber[-1]) for fiber in ordered]
    if any(secondary_sums[a] == secondary_sums[b]
           for fiber in ordered for a, b in pairwise(fiber)):
        raise ValueError("the secondary weights must break all primary ties")
    internal = sum(a & b == 0 for fiber in ordered for a, b in pairwise(fiber))
    boundary = sum(last & next_first == 0
                   for (_, last), (next_first, _) in pairwise(extremes))
    disjoint_extremes = sum(first & last == 0 for first, last in extremes)
    return internal, boundary, disjoint_extremes


def repeated_weights(primary, secondary, repetitions):
    primary_radix = 1 + sum(primary)
    secondary_radix = 1 + sum(secondary)
    primary_multiplier = secondary_radix ** repetitions
    return tuple(primary_multiplier * p * primary_radix ** j + s * secondary_radix ** j
                 for j in reversed(range(repetitions)) for p, s in zip(primary, secondary))


def check_repetition(seed, samples):
    rng = Random(seed)
    checked = 0
    for n in range(1, 6):
        for _ in range(samples):
            primary = tuple(rng.randrange(1, 16) for _ in range(n))
            secondary = rng.sample([1 << j for j in range(n)], n)
            a, b, d = fiber_statistics(block_fibers(primary), secondary)
            for r in range(1, 4):
                expected = (a + b) * sum(d ** j for j in range(r))
                actual = count(repeated_weights(primary, secondary, r))
                assert actual == expected, (primary, secondary, r, expected, actual)
                checked += 1
    return checked


def search(seed, samples, max_size):
    rng = Random(seed)
    for n in range(3, max_size + 1):
        best = None
        for _ in range(samples):
            largest = rng.randrange(2, 55)
            primary = tuple(sorted(rng.randrange(1, largest + 1) for _ in range(n)))
            fibers = block_fibers(primary)
            for _ in range(6):
                secondary = tuple(rng.sample([1 << j for j in range(n)], n))
                a, b, d = fiber_statistics(fibers, secondary)
                key = (d, a + b)
                if best is None or key > best[0]:
                    best = key, primary, secondary, a, b, d
        _, primary, secondary, a, b, d = best
        print(f"k={n}  D={d}  base={d ** (1 / n):.6f}  A={a}  B={b}  "
              f"primary={primary}  secondary={secondary}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=300)
    parser.add_argument("--through", type=int, default=9)
    args = parser.parse_args()
    if args.samples < 1 or args.through < 3:
        parser.error("use at least one sample and a size of at least three")
    print(f"Verified the exact repetition score on {check_repetition(1100, 24)} configurations",
          flush=True)
    search(1100, args.samples, args.through)
