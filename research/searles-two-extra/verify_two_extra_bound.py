"""Finite integer certificate for the all-dimensions two-extra Fibonacci bound."""

from dataclasses import dataclass
from itertools import product

from subset_counts import fib
from binary_grid_flips import (
    SUFFIX_CARRIES_WITH_PARITY,
    correlated_terms,
    disjoint_prefix,
    interior_terms,
    two_extra_max,
    unresolved_prefixes,
)


@dataclass(frozen=True)
class Index:
    """The exact integer (slope * 2**m + constant) / 3 on a fixed parity of m."""

    slope: int
    constant: int

    def __add__(self, other):
        if isinstance(other, int):
            return Index(self.slope, self.constant + 3 * other)
        return Index(self.slope + other.slope, self.constant + other.constant)

    def __sub__(self, other):
        if isinstance(other, int):
            return Index(self.slope, self.constant - 3 * other)
        return Index(self.slope - other.slope, self.constant - other.constant)

    def nonnegative(self, base):
        value = self.slope * (1 << base) + self.constant
        if value >= 0:
            assert self.slope >= 0
            return True
        assert self.slope <= 0
        return False

    def offset(self, base):
        offset, remainder = divmod(self.constant + self.slope * (1 << (base % 2)) % 3, 3)
        assert remainder == 0
        return offset


LAST = Index(3, -3)
ZERO = (0, 0, 0, 0)
TRANSFORMS = ((1, 0, 0, 0), (-1, 1, 0, 0), (1, -2, 1, 0), (-1, 3, -3, 1))


def frontier(base, lift=0):
    """Scale the three exceptional prefixes from length m-lift by 2**lift."""
    remainder = 1 << ((base - lift) % 2)
    scale = 1 << lift
    third = Index(1, -scale * remainder)
    two_thirds = Index(2, -scale * (2 * remainder % 3))
    last = Index(3, -3 * scale)
    return ((third, two_thirds), (third, last), (two_thirds, last))


def clipped_count(m, d, v):
    last = (1 << m) - 1
    if not 0 <= d <= last or v < 0:
        return 0
    low, high = max(0, last - d - v), min(last - d, v)
    if low > high:
        return 0
    return disjoint_prefix(d, high) - disjoint_prefix(d, low - 1)


def lower_bit(d, v):
    """Apply the clipped-count recurrence to the constant parts of the indices."""
    if d % 2 == 0:
        return ((d // 2, (v - 1) // 2),)
    return ((d // 2, v // 2), (d // 2 + 1, (v - 1) // 2))


class CountSequences:
    """Verify an annihilating recurrence for all needed clipped-count sequences."""

    def __init__(self, base):
        self.base = base
        states = list(product(range(4), range(-12, 13), range(4), range(-12, 13)))
        self.indices = {state: i for i, state in enumerate(states)}
        size = 1 << base
        initial = [
            clipped_count(base, a * size // 3 + d, b * size // 3 + v)
            for a, d, b, v in states
        ]
        transitions = [self.transitions(state) for state in states]
        values = [initial]
        for _ in range(4):
            previous = values[-1]
            values.append([sum(previous[i] for i in row) for row in transitions])

        # (E-1)^2(E^2-3E+1) applied to the whole state vector.
        assert all(e - 5 * d + 8 * c - 5 * b + a == 0 for a, b, c, d, e in zip(*values))
        self.initial_values = tuple(zip(*values[:4]))

    def transitions(self, state):
        a, d, b, v = state
        if (a == 0 and d < 0) or (a == 3 and d >= 0) or (b == 0 and v < 0):
            return ()
        residue = 1 << (self.base % 2)
        # floor(a*2**(m+2)/3) = 4*floor(a*2**m/3) + (a*2**m mod 3).
        return tuple(
            self.indices[a, new_d, b, new_v]
            for half_d, half_v in lower_bit(d + a * residue % 3, v + b * residue % 3)
            for new_d, new_v in lower_bit(half_d, half_v)
        )

    def valid_shift(self, d):
        return d.nonnegative(self.base) and (LAST - d).nonnegative(self.base)

    def samples(self, d, v):
        if not self.valid_shift(d) or not v.nonnegative(self.base):
            return ZERO
        if (v - LAST).nonnegative(self.base):
            v = LAST
        state = (d.slope, d.offset(self.base), v.slope, v.offset(self.base))
        return self.initial_values[self.indices[state]]


def linear_form(samples, coefficients):
    return sum(value * coefficient for value, coefficient in zip(samples, coefficients))


def target_samples(base, offset):
    return [fib(base + 2 * i + offset) for i in range(4)]


def verify_children(sequences):
    """Every child of an exceptional cell either recurs or is certified."""
    base = sequences.base
    recurring = set(frontier(base))
    found = set()
    certified = 0
    for p, k in frontier(base, lift=1):
        for p_bit, k_bit in product(range(2), repeat=2):
            child = (p + p_bit, k + k_bit)
            if child in recurring:
                found.add(child)
                continue
            for case in range(4):
                for profile in SUFFIX_CARRIES_WITH_PARITY:
                    terms = []
                    for d, v, odd in correlated_terms(*child, LAST, case, profile):
                        if sequences.valid_shift(d):
                            terms.append((sequences.samples(d, v), sequences.samples(d + 1, v), odd))
                    for suffix in (2, 3):
                        target = target_samples(base, suffix + 3)
                        for coefficients in TRANSFORMS:
                            total = 0
                            for left, right, odd in terms:
                                a = linear_form(left, coefficients)
                                b = linear_form(right, coefficients)
                                if suffix == 2:
                                    total += a + b + odd * max(a, b)
                                else:
                                    total += (1 + odd) * (a + b) + max(a, b)
                            assert total <= linear_form(target, coefficients), (base, child, case, profile)
                certified += 1
    assert found == recurring
    return certified


def verify_terminal(sequences):
    """Verify every exact completion with two bits left on each axis."""
    base = sequences.base
    target = target_samples(base, 3)
    checked = 0
    for p, k in frontier(base, lift=2):
        for x, y in product(range(4), repeat=2):
            p_full, k_full = p + x, k + y
            assert (p_full - 1).nonnegative(base)
            assert (k_full - p_full - 1).nonnegative(base)
            if not (LAST - k_full - 1).nonnegative(base):
                assert k_full == LAST
                continue
            for case in range(4):
                terms = [sequences.samples(d, v) for d, v in interior_terms(p_full, k_full, LAST, case)]
                for coefficients in TRANSFORMS:
                    total = sum(linear_form(term, coefficients) for term in terms)
                    assert total <= linear_form(target, coefficients), (base, p_full, k_full, case)
                checked += 1
    return checked


def verify():
    if not __debug__:
        raise RuntimeError("run the certificate with assertions enabled")
    expected = {
        (p, k, case)
        for p, k in ((85, 170), (85, 255), (170, 255))
        for case in range(4)
    }
    assert set(unresolved_prefixes(8, use_parity=True)) == expected
    child_count = sum(verify_children(CountSequences(base)) for base in (9, 10))
    terminal_count = sum(verify_terminal(CountSequences(base)) for base in (10, 11))
    for m in range(1, 10):
        score, _ = two_extra_max(m)
        assert score == fib(m + 3)
    print(f"Verified 8-bit base, {child_count} child cases and {terminal_count} terminal cases.")
    print("Binary block plus two extra weights has exact maximum F_(m+3) in all dimensions.")


if __name__ == "__main__":
    verify()
