"""Check the shift, matching, and exponent inequalities in narrow-phase-bins.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


def check_dense_shifts(rng: Random) -> int:
    checked = 0
    for height in (80, 101, 130, 200, 311):
        size = (57 * height + 99) // 100
        for trial in range(50):
            offsets = set(rng.sample(range(1, height + 1), size + trial % 9))
            denominator = rng.randrange(2, height**2)
            theta = Fraction(rng.randrange(1, denominator // 2 + 1), denominator)
            shift = min(height // 40, int(1 / (2 * theta)))
            assert 0 < shift <= height // 40
            assert min(1, height * theta) / 80 <= shift * theta <= Fraction(1, 2)
            overlap = len(offsets & {offset + shift for offset in offsets})
            assert overlap >= 2 * len(offsets) - height - shift >= Fraction(height, 10)
            checked += 1
    return checked


def check_pair_grouping(rng: Random) -> tuple[int, int]:
    separated = crowded = 0
    width = 20
    for height in (100, 200, 350):
        bins = 2 * height
        period = bins * width
        for trial in range(80):
            if trial % 2:
                phases = [rng.randrange(period) for _ in range(3 * height // 5)]
            else:
                origin = rng.randrange(period)
                phases = [
                    (origin + rng.randrange(width)) % period
                    for _ in range(3 * height // 5)
                ]
            remaining = phases.copy()
            count = 0
            while count < height // 100:
                pair = next(
                    (
                        (i, j) for i, j in combinations(range(len(remaining)), 2)
                        if width <= (remaining[i] - remaining[j]) % period <= period - width
                    ),
                    None,
                )
                if pair is None:
                    break
                i, j = pair
                del remaining[j]
                del remaining[i]
                count += 1
            if count == height // 100:
                separated += 1
            else:
                occupancies = Counter(phase // width for phase in remaining)
                assert len(occupancies) <= 4
                assert 10 * max(occupancies.values()) >= height
                crowded += 1
    assert separated and crowded
    return separated, crowded


def check_exponents() -> None:
    height_power = Fraction(8, 7)
    bin_log_power = Fraction(5, 14)
    pair_power = Fraction(5, 7)
    assert 3 - 2 * height_power == pair_power == 2 * bin_log_power
    assert Fraction(3, 2) * pair_power - (1 + height_power) / 2 == 0
    assert Fraction(5, 4) - Fraction(3, 2) * pair_power - bin_log_power / 2 == 0
    assert 2 * pair_power - 1 - height_power / 2 < 0


if __name__ == "__main__":
    random = Random(208)
    shifts = check_dense_shifts(random)
    separated, crowded = check_pair_grouping(random)
    check_exponents()
    print(f"{shifts} dense shifts, {separated} separated and {crowded} crowded cases passed")
    print("4 rational exponent inequalities passed")
