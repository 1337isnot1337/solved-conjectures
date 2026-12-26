"""Exact one-weight extension experiments for Erdős problem 1100."""

from collections import defaultdict
from itertools import pairwise
from math import gcd
from random import Random
import argparse


def subset_order(weights):
    if any(w <= 0 for w in weights):
        raise ValueError("weights must be positive")
    sums = [(0, 0)]
    for i, w in enumerate(weights):
        sums.extend((value + w, mask | (1 << i)) for value, mask in sums[:])
    sums.sort()
    if any(a[0] == b[0] for a, b in pairwise(sums)):
        raise ValueError("subset sums must be distinct")
    return sums


def count(weights):
    return sum(a & b == 0 for (_, a), (_, b) in pairwise(subset_order(weights)))


def flippable_count(weights):
    """Count disjoint pairs whose every common translate is adjacent."""
    seen = defaultdict(int)
    for (_, a), (_, b) in pairwise(subset_order(weights)):
        seen[a & ~b, b & ~a] += 1
    return sum(hits == 1 << (len(weights) - (a | b).bit_count())
               for (a, b), hits in seen.items())


def extension_chambers(weights):
    """Yield (twice a sample shift, exact count) for every positive chamber."""
    sums, masks = map(list, zip(*subset_order(weights)))
    size = len(sums)
    events = defaultdict(int)
    events[0] = 0

    def update(lo, hi, delta):
        lo = max(0, lo)
        if hi is not None and hi <= lo:
            return
        events[lo] += delta
        if hi is not None:
            events[hi] -= delta

    # Keep non-scoring crossings too so each sample avoids every tie.
    for i, a in enumerate(sums):
        for b in sums[:i]:
            events[a - b] += 0

    # An unshifted good edge survives except when it has a shifted blocker.
    for i in range(size - 1):
        if masks[i] & masks[i + 1]:
            continue
        events[0] += 1
        lo = hi = 0
        for b in reversed(sums[:i + 1]):
            start, end = sums[i] - b, sums[i + 1] - b
            if start > hi:
                update(lo, hi, -1)
                lo = start
            hi = end
        update(lo, hi, -1)

    # A crossing edge needs no intervening neighbor from either copy.
    for i, a in enumerate(sums):
        for j, b in enumerate(sums):
            if masks[i] & masks[j]:
                continue
            lo = max(sums[i - 1] - b if i else 0,
                     a - sums[j + 1] if j + 1 < size else 0)
            upper = []
            if i + 1 < size:
                upper.append(sums[i + 1] - b)
            if j:
                upper.append(a - sums[j - 1])
            update(lo, min(upper) if upper else None, 1)

    score = 0
    endpoints = sorted(events)
    for left, right in pairwise(endpoints):
        score += events[left]
        yield left + right, score
    last = endpoints[-1]
    yield 2 * last + 1, score + events[last]


def extension(weights, twice_shift):
    values = tuple(sorted([2 * w for w in weights] + [twice_shift]))
    divisor = gcd(*values)
    return tuple(w // divisor for w in values)


def verify(seed, samples):
    rng = Random(seed)
    checked = 0
    for n in range(1, 7):
        done = 0
        while done < samples:
            weights = rng.sample(range(1, 2000), n)
            try:
                chambers = list(extension_chambers(weights))
            except ValueError:
                continue
            for shift, predicted in chambers:
                actual = count(extension(weights, shift))
                if predicted != actual:
                    raise AssertionError((weights, shift, predicted, actual))
                checked += 1
            done += 1
    return checked


def beam_search(max_size, width, objective):
    beam = [(1, (1,))]
    fib = [0, 1]
    for _ in range(max_size):
        fib.append(fib[-1] + fib[-2])
    for n in range(2, max_size + 1):
        candidates = {}
        for _, weights in beam:
            for shift, score in extension_chambers(weights):
                result = extension(weights, shift)
                if result not in candidates:
                    candidates[result] = score if objective == "adjacency" else flippable_count(result)
        beam = sorted(((score, w) for w, score in candidates.items()),
                      key=lambda row: (-row[0], sum(row[1]), row[1]))[:width]
        score, weights = beam[0]
        if objective == "adjacency":
            assert count(weights) == score
            baseline = 2 * fib[n] + n - 3 if n >= 3 else None
        else:
            assert flippable_count(weights) == score
            baseline = fib[n + 1]
        print(f"k={n}: found {score}, published construction {baseline}, weights {weights}",
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=10, help="validation bases per dimension")
    parser.add_argument("--through", type=int, default=8, help="largest beam dimension")
    parser.add_argument("--width", type=int, default=12, help="beam width")
    parser.add_argument("--objective", choices=("adjacency", "flippable"), default="adjacency")
    args = parser.parse_args()
    print(f"Verified {verify(1100, args.samples):,} chambers against direct sorting", flush=True)
    beam_search(args.through, args.width, args.objective)


if __name__ == "__main__":
    main()
