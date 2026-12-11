"""Finite cross-checks for COEFFICIENTS.md. No cutoff for the theorem is assumed."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod


def flattened(permutation):
    used = set()
    sizes, word = [], []
    for i in range(len(permutation)):
        if i in used:
            continue
        start = len(word)
        while i not in used:
            word.append(i)
            used.add(i)
            i = permutation[i]
        sizes.append(len(word) - start)
    inversions = sum(x > y for j, y in enumerate(word) for x in word[:j])
    return tuple(sorted(sizes)), sizes[0], inversions


def check_profile(profile, by_first):
    """Compare raw permutations to (7), its two differences and the mean shift."""
    target = sum(by_first.values(), Counter())
    extras = [a - 1 for a in profile if a > 1]
    p = sum(extras)
    factor = prod(factorial(n) for n in Counter(extras).values())
    counts = [Counter() for _ in range(min(2, p) + 1)]
    slots = 0
    for assignment in permutations(range(1, len(profile) + 1), len(extras)):
        slots += 1
        lengths = []
        for j, d in zip(assignment, extras):
            start = j + sum(e for k, e in zip(assignment, extras) if k < j)
            lengths.extend(range(start, start + d))
        for order, count in enumerate(counts):
            for endpoint in product((0, 1), repeat=order):
                shift = sum(s * b for s, b in zip(endpoint, lengths))
                sign = (-1) ** sum(endpoint)
                for point in product(*(range(b) for b in lengths[order:])):
                    count[shift + sum(point)] += sign

    for order, count in enumerate(counts):
        for t in range(max(max(count), max(target) + order) + 1):
            actual = target[t]
            if order >= 1:
                actual -= target[t - 1]
            if order == 2:
                actual += target[t - 2] - target[t - 1]
            assert count[t] == factor * actual, (profile, order, t)

    def mean(histogram):
        return Fraction(sum(x * n for x, n in histogram.items()), histogram.total())

    for a, branch in by_first.items():
        shift = sum(Fraction(b * (a - b), 2 * (a + b)) for b in profile)
        assert mean(branch) - mean(target) == shift, (profile, a)
    return slots


def main():
    profiles = orders = words = branches = 0
    for n in range(1, 9):
        hist = defaultdict(lambda: defaultdict(Counter))
        for permutation in permutations(range(n)):
            profile, first, inv = flattened(permutation)
            hist[profile][first][inv] += 1
            words += 1
        for profile, by_first in hist.items():
            orders += check_profile(profile, by_first)
            profiles += 1
            branches += len(by_first)
    print(f"{words} permutations, {profiles} profiles, {orders} slot assignments, "
          f"{branches} first-cycle means. All checks passed.")


if __name__ == "__main__":
    main()
