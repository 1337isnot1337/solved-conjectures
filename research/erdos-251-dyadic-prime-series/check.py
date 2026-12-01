"""Exact small checks for the two block arguments. Run with Python 3."""
from fractions import Fraction
from itertools import accumulate, product
from math import ceil, floor, isqrt, prod


def binary_value(digits):
    value = 0
    for digit in digits:
        value = 2 * value + digit
    return value


def tail_before(half_gaps, tail):
    for gap in reversed(half_gaps):
        tail = (gap + tail) / 2
    return tail


def check_decoding():
    cases = inside = outside_misses = 0
    for k, length in product(range(1, 4), repeat=2):
        scale = 2**length
        tails = [Fraction(x) for x in (0, scale, 3 * scale)]
        tails += [Fraction(1, 3), Fraction(7, 3), scale + Fraction(1, 3)]
        for gaps in product(range(1, 5), repeat=k + length):
            bits = binary_value(gap % 2 for gap in gaps[:k])
            coarse = binary_value(gap // 2 for gap in gaps[:k])
            guard = Fraction(binary_value(2 * (gap // 2) for gap in gaps[k:]), scale)
            for tail in tails:
                end = tail_before(gaps[k:], tail)
                start = tail_before(gaps[:k], end)
                phase = start - floor(start)
                initial = ceil(guard - (end - floor(end)))
                candidate = floor(2**k * phase) - 2 * coarse - initial
                correction = floor(end) - initial
                assert (candidate - bits - correction) % 2**k == 0
                assert 0 <= correction < 1 + tail / scale
                hit = (candidate - bits) % 2**k in (0, 1)
                if tail <= scale:
                    assert hit
                    inside += 1
                else:
                    outside_misses += int(not hit)
                cases += 1
    print(f'{cases} decoding cases, {inside} in range, {outside_misses} misses outside.')


def fibonacci(index):
    left, right = 0, 1
    for _ in range(index):
        left, right = right, left + right
    return left


def primes_upto(bound):
    return [n for n in range(2, bound + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def is_admissible(offsets):
    return all(len({x % p for x in offsets}) < p for p in primes_upto(len(offsets)))


def check_pattern_counts():
    for k in range(1, 8):
        words = list(product((0, 1), repeat=k))
        largest_individual = largest_joint = 0
        for quotients in product(range(3), repeat=k):
            survivors = [0, 0, 0]
            for bits in words:
                gaps = [4*v + 2*b for v, b in zip(quotients, bits)]
                residues = {h % 3 for h in accumulate(gaps, initial=0)}
                if len(residues) < 3:
                    survivors[0] += 1
                for omitted in (1, 2):
                    if omitted not in residues:
                        survivors[omitted] += 1
            largest_individual = max(largest_individual, survivors[0])
            largest_joint = max(largest_joint, *survivors[1:])
        assert largest_individual == fibonacci(k + 3) - 1
        assert largest_joint == fibonacci(k + 2)

        # A longer-period backbone makes the all-prime construction easy to test.
        period = prod(p for p in primes_upto(2*(k+1)) if p != 2)
        spacings = [max(period, 3) * (4 if i % 2 == 0 else 2) for i in range(k)]
        centers = list(accumulate(spacings, initial=0))
        all_words, joint_words, joint_union = set(), set(), set()
        for states in product((0, 1), repeat=k + 1):
            positions = [x + 2*s for x, s in zip(centers, states)]
            gaps = [b-a for a, b in zip(positions, positions[1:])]
            if [g//4 for g in gaps] != [g//4 for g in spacings]:
                continue
            word = tuple(g//2 % 2 for g in gaps)
            normalized = {x - positions[0] for x in positions}
            assert is_admissible(normalized)
            all_words.add(word)
            if states[0] == 0:
                joint_words.add(word)
                joint_union.update(normalized)
        assert len(all_words) == largest_individual
        assert len(joint_words) == largest_joint and is_admissible(joint_union)
        print(f'k={k}: {largest_individual} individual, {largest_joint} joint')


if __name__ == '__main__':
    check_decoding()
    check_pattern_counts()
