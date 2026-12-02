"""Check the insertion probability and finite palette argument exactly."""
from fractions import Fraction
from functools import cache
from itertools import product
from random import Random


def insertion_probability(probabilities):
    mass = [Fraction(1)]
    for probability in probabilities:
        updated = [Fraction(0)] * (len(mass) + 1)
        for count, weight in enumerate(mass):
            updated[count] += weight * (1 - probability)
            updated[count + 1] += weight * probability
        mass = updated
    return sum(weight * Fraction(count + 1, 2 ** count) for count, weight in enumerate(mass))


def longest_clique_sequence(hues, threshold):
    roles = hues + 1
    blocks = list(product(range(hues), repeat=roles))

    @cache
    def longest(counts):
        best = 0
        for block in blocks:
            if any(block[left] == block[right] and
                   max(counts[left * hues + block[left]], counts[right * hues + block[right]]) == threshold
                   for right in range(roles) for left in range(right)):
                continue
            updated = list(counts)
            for role, hue in enumerate(block):
                index = role * hues + hue
                updated[index] = min(threshold, updated[index] + 1)
            assert tuple(updated) != counts
            best = max(best, 1 + longest(tuple(updated)))
        return best

    return longest((0,) * (roles * hues))


rng = Random(761)
for _ in range(300):
    probabilities = [Fraction(rng.randrange(5), 4) for _ in range(rng.randrange(1, 9))]
    expected = 1 + sum((p / (2 - p) for p in probabilities), Fraction(0))
    for p in probabilities:
        expected *= 1 - p / 2
    assert insertion_probability(probabilities) == expected
for hues, threshold in [(1, 3), (2, 1), (2, 2), (2, 3)]:
    assert longest_clique_sequence(hues, threshold) <= (hues + 1) * hues * threshold
print("300 exact probabilities and four exhaustive block counts passed")
