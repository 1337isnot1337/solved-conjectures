"""Finite checks for the reciprocal-density charges in harmonic-scales.md."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def check_range_charges():
    """Counts may rise again, but a dropped slot cannot be reused."""
    checked = 0
    for counts in product((1, 2, 3, 4, 7, 8), repeat=6):
        # Unit of charge is 8 positions. Maximize the charge of a subset
        # lost in one dyadic range by allocating slots to the largest
        # rates first. The earliest count in that range bounds the pool.
        for power in range(4):
            a = 1 << power
            events = [m for m in counts if a * m <= 8 < 2 * a * m]
            if events:
                largest_rate = Fraction(8, min(events))
                assert largest_rate * events[0] <= 16
                checked += 1
    return checked


def check_paths(seed):
    """Nested partition with low-density deletions and unused donors."""
    rng = Random(seed)
    depth = 7
    size = 1 << depth
    total = size * 4
    width = [1 << (depth - j) for j in range(depth + 1)]
    slots = list(range(total))
    labels = [int(size * rng.random() ** 2) for _ in slots]
    leakage = Counter()
    charged = Counter()
    charges = Counter()
    removed = Counter()
    bins = [[(j, x // w) for j, w in enumerate(width)] for x in range(size)]
    for step in range(1, depth + 1):
        current = [b[: step + 1] for b in bins]
        m = Counter()
        for i in slots:
            m.update(current[labels[i]])
        # Extra donor mass. Prospective targets all occur in the count
        # before deletion, but unused donors need not occur in later steps.
        for _ in range(rng.randrange(28)):
            m.update(current[rng.randrange(size)])
        ratio = {c: Fraction(4 * width[c[0]], n) for c, n in m.items()}
        keep = []
        for i in slots:
            chain = current[labels[i]]
            high = [c for c in chain if ratio[c] > 4]
            weights = [c for c in chain if 1 <= ratio[c] <= 4]
            if high:
                removed["first"] += 1
                for c in high:
                    leakage[c] += 1
                    assert leakage[c] <= width[c[0]]
            elif sum(ratio[c] for c in weights) > 9:
                removed["second"] += 1
                for c in weights:
                    power = int(ratio[c]).bit_length() - 1
                    charges[c, power] += ratio[c]
                    assert charges[c, power] <= 8 * width[c[0]]
            else:
                keep.append(i)
        live_cells = {c for i in keep for c in current[labels[i]]}
        point_sum = Fraction(0)
        for chain in current:
            cost = sum((ratio[c] for c in chain if c in live_cells), Fraction(0))
            assert cost <= 9 + len(chain)
            point_sum += cost
        assert point_sum == sum(width[c[0]] * ratio[c] for c in live_cells)
        for c in live_cells:
            charged[c] += 1
        slots = [i for i in keep if rng.randrange(12)]
        # Representatives can change position inside the active leaf.
        for i in slots:
            w = width[step]
            labels[i] = labels[i] // w * w + rng.randrange(w)
    removed["cell visits"] = sum(charged.values())
    return removed


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Count sequences and occupied ranges:", check_range_charges())
    summary = Counter()
    for seed in range(80):
        summary.update(check_paths(153100 + seed))
    assert summary["first"] and summary["second"]
    print("Nested seven-step examples:", dict(sorted(summary.items())))


if __name__ == "__main__":
    main()
