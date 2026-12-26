"""Sweep the number of flippable pairs as one positive weight varies."""

import argparse
from collections import Counter, defaultdict
from itertools import pairwise
from random import Random

from binary_blocks import fib
from extension_sweep import extension, flippable_count, subset_order


def submasks(mask):
    value = mask
    while True:
        yield value
        if value == 0:
            return
        value = (value - 1) & mask


def orbit_score_events(weights):
    """Return score changes indexed by an integer shift endpoint."""
    sums, masks = map(tuple, zip(*subset_order(weights)))
    size = len(sums)
    full = size - 1
    place = [0] * size
    for i, mask in enumerate(masks):
        place[mask] = i
    changes = defaultdict(int, {0: 0})

    def add(lo, hi, score):
        if hi is None or lo < hi:
            changes[lo] += score
            if hi is not None:
                changes[hi] -= score

    base_orbits = Counter((a & ~b, b & ~a) for a, b in pairwise(masks))
    for (a, b), hits in base_orbits.items():
        free = full ^ (a | b)
        if hits != 1 << free.bit_count():
            continue
        add(0, None, 1)
        blocked = []
        for common in submasks(free):
            i = place[a | common]
            left, right = sums[i], sums[i + 1]
            for point in sums[:i + 1]:
                blocked.append((left - point, right - point))
            for point in sums[i + 1:]:
                blocked.append((point - right, point - left))
        lo, hi = 0, 0
        for left, right in sorted(blocked):
            if left > hi:
                add(lo, hi, -1)
                lo, hi = left, right
            else:
                hi = max(hi, right)
        add(lo, hi, -1)

    for a in range(size):
        for b in submasks(full ^ a):
            lo, hi = 0, None
            for common in submasks(full ^ (a | b)):
                i, j = place[a | common], place[b | common]
                if i:
                    lo = max(lo, sums[i - 1] - sums[j])
                if j + 1 < size:
                    lo = max(lo, sums[i] - sums[j + 1])
                if i + 1 < size:
                    cap = sums[i + 1] - sums[j]
                    hi = cap if hi is None else min(hi, cap)
                if j:
                    cap = sums[i] - sums[j - 1]
                    hi = cap if hi is None else min(hi, cap)
                if hi is not None and hi <= lo:
                    break
            else:
                add(lo, hi, 1)
    return changes


def flippable_chambers(weights, all_crossings=False):
    changes = orbit_score_events(weights)
    if all_crossings:
        sums, masks = map(tuple, zip(*subset_order(weights)))
        value = dict(zip(masks, sums))
        full = len(sums) - 1
        for a in masks:
            for b in submasks(full ^ a):
                diff = value[a] - value[b]
                if diff > 0:
                    changes[diff] += 0
    score = 0
    endpoints = sorted(changes)
    for left, right in pairwise(endpoints):
        score += changes[left]
        yield 2 * left + 1, score
        if right - left > 1:
            yield 2 * right - 1, score
    last = endpoints[-1]
    yield 2 * last + 1, score + changes[last]


def validate(samples):
    rng = Random(1100)
    checked = 0
    for n in range(1, 7):
        done = 0
        while done < samples:
            weights = tuple(rng.sample(range(1, 200), n))
            try:
                chambers = list(flippable_chambers(weights, all_crossings=True))
            except ValueError:
                continue
            for shift, score in chambers:
                observed = flippable_count(extension(weights, shift))
                assert observed == score, (weights, shift, observed, score)
                checked += 1
            done += 1
    return checked


def beam(through, width):
    previous = [(1, (1,))]
    for n in range(2, through + 1):
        candidates = {}
        for _, weights in previous:
            for shift, score in flippable_chambers(weights):
                result = extension(weights, shift)
                candidates[result] = score
        previous = sorted(((score, w) for w, score in candidates.items()),
                          key=lambda row: (-row[0], sum(row[1]), row[1]))[:width]
        score, weights = previous[0]
        assert flippable_count(weights) == score
        print(f"k={n} found={score} Fibonacci={fib(n + 1)} weights={weights}", flush=True)
        if score > fib(n + 1):
            return


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=12)
    parser.add_argument("--through", type=int, default=10)
    parser.add_argument("--width", type=int, default=20)
    args = parser.parse_args()
    if args.samples < 1 or args.through < 2 or args.width < 1:
        parser.error("use positive samples and width, and a size of at least two")
    print(f"Verified {validate(args.samples):,} shift samples with direct sorting", flush=True)
    beam(args.through, args.width)
