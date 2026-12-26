"""Exactly optimize one primary and secondary coordinate of a repeated block."""

import argparse
from collections import defaultdict
from itertools import pairwise
from math import gcd, sqrt
from random import Random

from block_repetition import subset_sums, block_fibers, fiber_statistics


def fiber_endpoints(primary, secondary):
    """Return primary sums and secondary minima and maxima with their masks."""
    by_sum = {}
    for mask, (total, score) in enumerate(zip(subset_sums(primary), subset_sums(secondary))):
        if total not in by_sum:
            by_sum[total] = ((score, mask), (score, mask))
        else:
            lo, hi = by_sum[total]
            by_sum[total] = (min(lo, (score, mask)), max(hi, (score, mask)))
    return sorted(by_sum.items())


def joint_coordinate(primary, secondary):
    """Return max D, new primary weight, and twice the new secondary weight."""
    fibers = fiber_endpoints(primary, secondary)
    baseline = sum(a[1] & b[1] == 0 for _, (a, b) in fibers)
    best = baseline, sum(primary) + 1, 0
    starts = defaultdict(int)
    events = defaultdict(lambda: defaultdict(int))
    for j, (t, ((a, alo), (b, ahi))) in enumerate(fibers):
        unchanged = int(alo & ahi == 0)
        for i in range(j):
            u, ((c, clo), (d, chi)) = fibers[i]
            offset = t - u
            before = int(clo & ahi == 0)
            after = int(alo & chi == 0)
            cut_min = a - c
            cut_max = b - d
            middle = unchanged if cut_min < cut_max else 0
            starts[offset] += before - unchanged
            events[offset][min(cut_min, cut_max)] += middle - before
            events[offset][max(cut_min, cut_max)] += after - middle
    for offset, changes in events.items():
        cuts = sorted(changes)
        score = baseline + starts[offset]
        if score > best[0]:
            best = score, offset, 2 * cuts[0] - 1
        for left in cuts[:-1]:
            score += changes[left]
            if score > best[0]:
                best = score, offset, 2 * left + 1
        score += changes[cuts[-1]]
        if score > best[0]:
            best = score, offset, 2 * cuts[-1] + 1
    return best


def brute_coordinate(primary, secondary):
    sums = subset_sums(primary)
    scores = subset_sums(secondary)
    shifts = {t - u for t in sums for u in sums if t > u}
    shifts.add(sum(primary) + 1)
    best = 0
    for shift in shifts:
        cuts = sorted({scores[i] - scores[j] for i, t in enumerate(sums)
                       for j, u in enumerate(sums) if t - u == shift})
        samples = ([2 * cuts[0] - 1] + [a + b for a, b in pairwise(cuts)]
                   + [2 * cuts[-1] + 1]) if cuts else [0]
        fibers = block_fibers((*primary, shift))
        for score in samples:
            d = fiber_statistics(fibers, (*[2 * s for s in secondary], score))[2]
            best = max(best, d)
    return best


def positive_secondary(primary, secondary):
    """Adding a multiple of primary weight preserves every order inside a fiber."""
    shift = max(0, max((1 - s + p - 1) // p for p, s in zip(primary, secondary)))
    adjusted = [s + shift * p for p, s in zip(primary, secondary)]
    factor = gcd(*adjusted)
    return [s // factor for s in adjusted]


def improve(primary, secondary, rng, rounds):
    primary = list(primary)
    secondary = list(secondary)
    current = fiber_statistics(block_fibers(primary), secondary)[2]
    for _ in range(rounds):
        improved = False
        order = list(range(len(primary)))
        rng.shuffle(order)
        for i in order:
            other_primary = primary[:i] + primary[i + 1:]
            other_secondary = secondary[:i] + secondary[i + 1:]
            score, p, twice_s = joint_coordinate(other_primary, other_secondary)
            assert score >= current
            if score == current:
                continue
            primary[i] = p
            secondary = [2 * s for s in secondary]
            secondary[i] = twice_s
            secondary = positive_secondary(primary, secondary)
            current = score
            improved = True
        if not improved:
            break
    assert current == fiber_statistics(block_fibers(primary), secondary)[2]
    return current, tuple(primary), tuple(secondary)


def verify():
    rng = Random(73522)
    checked = 0
    for n in range(1, 6):
        for _ in range(30):
            primary = tuple(rng.randrange(1, 16) for _ in range(n))
            secondary = tuple(rng.sample([1 << i for i in range(n)], n))
            score, p, twice_s = joint_coordinate(primary, secondary)
            assert score == brute_coordinate(primary, secondary)
            d = fiber_statistics(block_fibers((*primary, p)),
                                 (*[2 * s for s in secondary], twice_s))[2]
            assert d == score
            checked += 1
    return checked


def run(through, trials, rounds):
    rng = Random(1100)
    best_previous = None
    phi = (1 + sqrt(5)) / 2
    for n in range(3, through + 1):
        best = None
        for j in range(trials):
            if j % 2 and best_previous:
                _, old_primary, old_secondary = best_previous
                pmax = max(old_primary)
                primary = (*old_primary, rng.randint(1, 2 * pmax))
                secondary = (*old_secondary, sum(old_secondary) + 1)
            else:
                largest = rng.randint(3, max(4, 2 ** (n - 3)))
                primary = tuple(rng.randint(1, largest) for _ in range(n))
                secondary = tuple(rng.sample([1 << i for i in range(n)], n))
            result = improve(primary, secondary, rng, rounds)
            if best is None or result[0] > best[0]:
                best = result
        best_previous = best
        d, primary, secondary = best
        print(f"k={n} D={d} base={d ** (1/n):.6f} threshold={phi**n:.3f} "
              f"primary={primary} secondary={secondary}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=10)
    parser.add_argument("--trials", type=int, default=24)
    parser.add_argument("--rounds", type=int, default=8)
    args = parser.parse_args()
    if args.through < 3 or args.trials < 1 or args.rounds < 1:
        parser.error("use size at least three and positive trials and rounds")
    print(f"Verified {verify()} joint coordinate optimizations against direct sorting", flush=True)
    run(args.through, args.trials, args.rounds)
