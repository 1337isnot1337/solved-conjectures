"""Verify binary-block adjacency formulas from exact integer subset orders."""

from itertools import combinations
from random import Random

from extension_sweep import count


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def disjoint_shift(m, shift):
    """Number of m-bit x with no overflow in x+shift and x & (x+shift) = 0."""
    shift = abs(shift)
    if shift >= 1 << m:
        return 0
    no_carry, carry = 1, 0
    for i in range(m):
        if shift & (1 << i):
            carry += no_carry
        else:
            no_carry += carry
    return no_carry


def one_extra(m, shift_floor):
    if shift_floor >= (1 << m) - 1:
        return m + 1
    return (shift_floor.bit_length() + disjoint_shift(m, shift_floor)
            + disjoint_shift(m, shift_floor + 1))


def perturbed_bound(m, q, error, scale):
    """Upper bound after normalizing the nominal powers to 1, 2, 4, ... ."""
    single_offsets = (scale + 2 * error) // scale
    paired_offsets = (2 * scale + 4 * error) // scale + 1
    pairs = (3**q - 1) // 2
    return (single_offsets + pairs * paired_offsets) * fib(m + 1)


def check_one_extra(limit):
    for m in range(1, limit + 1):
        maximum = 0
        for shift in range((1 << m) + 1):
            direct_shift = sum(x & (x + shift) == 0 for x in range((1 << m) - shift))
            assert direct_shift == disjoint_shift(m, shift), (m, shift)
            binary = [2 << i for i in range(m)]
            direct = count(binary + [2 * shift + 1])
            assert direct == one_extra(m, shift), (m, shift, direct)
            maximum = max(maximum, direct)
        assert maximum == fib(m + 2) + m - 1, (m, maximum)


def check_perturbed(samples):
    rng = Random(1100)
    checked = 0
    scale = 128
    for m in range(1, 8):
        for q in range(4):
            for _ in range(samples):
                perturbations = [rng.randint(-scale // 3, scale // 3) for _ in range(m)]
                binary = [(scale << i) + e for i, e in enumerate(perturbations)]
                extras = rng.sample(range(1, 2 * scale << m), q)
                weights = binary + extras
                try:
                    score = count(weights)
                except ValueError:
                    continue
                bound = perturbed_bound(m, q, sum(map(abs, perturbations)), scale)
                assert score <= bound, (weights, score, bound)
                checked += 1
    return checked


def check_binary_blocks():
    scale = 16
    checked = 0
    for m in range(1, 7):
        binary = [scale << i for i in range(m)]
        for q in range(4):
            for offsets in combinations([1, 5, 10, 16, 23, 43, 79, 123], q):
                try:
                    actual = count(binary + list(offsets))
                except ValueError:
                    continue
                assert actual <= m + (3**q - 1) // 2 * fib(m + 2)
                checked += 1
    return checked


if __name__ == "__main__":
    check_one_extra(10)
    print("Single extra weight: exact count and maximum verified through m=10")
    print(f"Exact binary block bound: {check_binary_blocks()} configurations")
    print(f"Perturbed binary block bound: {check_perturbed(40)} configurations")
